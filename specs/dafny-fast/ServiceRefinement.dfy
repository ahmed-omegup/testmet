include "ConnectionProjection.dfy"

module FastServiceRefinement {
  import opened FastEngine
  import opened FastIndexes
  import opened FastIndexSpec
  import opened FastConnectionProjection

  datatype WireDocState = WireDocState(
    hasScore: bool, score: int, hasTimestamp: bool, timestamp: int)

  datatype WireEvent = WireEvent(
    sequence: nat, connectionId: int, kind: EventKind, docId: int,
    oldState: WireDocState, newState: WireDocState)

  datatype ServiceState = ServiceState(
    active: set<(int, int, int)>,
    outbox: map<(nat, int, int), WireEvent>,
    lastSequence: nat)

  ghost function EngineMatches(engine: Engine, hasOld: bool, oldScore: int, id: int): set<int>
    reads engine, engine.ranges, engine.ranges.docs, engine.ranges.docs.Repr,
      engine.ranges.queryIndex, engine.ranges.queryIndex.Repr
  {
    if !hasOld then {}
    else set queryId: int | queryId in EntryIdsOf(engine.ranges.queryIndex.Entries()) &&
      exists entry: IndexEntry ::
        entry in engine.ranges.queryIndex.Entries() &&
        entry.id == queryId &&
        EntryMatches(entry, oldScore,
          EntriesBeforeRank(engine.ranges.docs.Entries(), oldScore, true, id))
  }

  ghost function AssociationsFor(connections: map<int, set<int>>, docId: int,
      queries: set<int>): set<(int, int, int)> {
    set queryId: int, connectionId: int |
      queryId in queries && queryId in connections.Keys &&
      connectionId in connections[queryId]
    :: (connectionId, queryId, docId)
  }

  ghost function AssociationsOfDocument(active: set<(int, int, int)>,
      docId: int): set<(int, int, int)> {
    set association: (int, int, int) | association in active && association.2 == docId
  }

  ghost function ActiveQueries(active: set<(int, int, int)>,
      connectionId: int, docId: int): set<int> {
    set association: (int, int, int) |
      association in active && association.0 == connectionId && association.2 == docId
      :: association.1
  }

  ghost function ReplaceDocumentAssociations(active: set<(int, int, int)>,
      connections: map<int, set<int>>, docId: int, matched: seq<int>):
      set<(int, int, int)> {
    (set association: (int, int, int) |
      association in active && association.2 != docId) +
    AssociationsFor(connections, docId, QueryIds(matched))
  }

  ghost function WireStateFor(hasScore: bool, score: int,
      hasTimestamp: bool, timestamp: int): WireDocState {
    WireDocState(hasScore, score, hasTimestamp, timestamp)
  }

  ghost function WireFor(result: Result, sequence: nat, connectionId: int,
      kind: EventKind, oldHasTimestamp: bool, oldTimestamp: int,
      newHasTimestamp: bool, newTimestamp: int): WireEvent
    requires kind != NoEvent
    requires kind == Added ==> result.hasNew
    requires kind == Updated ==> result.hasOld && result.hasNew
    requires kind == Removed ==> result.hasOld
  {
    WireEvent(
      sequence,
      connectionId,
      kind,
      result.docId,
      WireStateFor(kind == Updated || kind == Removed,
        result.oldScore,
        (kind == Updated || kind == Removed) && oldHasTimestamp,
        oldTimestamp),
      WireStateFor(kind == Added || kind == Updated,
        result.newScore,
        (kind == Added || kind == Updated) && newHasTimestamp,
        newTimestamp))
  }

  ghost function WireOutboxDelta(result: Result, connections: map<int, set<int>>,
      sequence: nat, oldHasTimestamp: bool, oldTimestamp: int,
      newHasTimestamp: bool, newTimestamp: int): map<(nat, int, int), WireEvent>
    requires !result.hasOld ==> result.matchedOld == []
    requires !result.hasNew ==> result.matchedNew == []
  {
    map connectionId: int |
      connectionId in ProjectEvents(result, connections).Keys &&
      ProjectEvents(result, connections)[connectionId] != NoEvent
    :: (sequence, connectionId, result.docId) :=
      WireFor(result, sequence, connectionId,
        ProjectEvents(result, connections)[connectionId],
        oldHasTimestamp, oldTimestamp, newHasTimestamp, newTimestamp)
  }

  lemma AssociationProjectionExact(active: set<(int, int, int)>,
      connections: map<int, set<int>>, docId: int, matched: seq<int>,
      connectionId: int)
    requires AssociationsOfDocument(active, docId) ==
      AssociationsFor(connections, docId, QueryIds(matched))
    ensures ActiveQueries(active, connectionId, docId) ==
      WatchedQueries(connectionId, matched, connections)
  {
    forall queryId: int
      ensures queryId in ActiveQueries(active, connectionId, docId) <==>
        queryId in WatchedQueries(connectionId, matched, connections)
    {
      assert (connectionId, queryId, docId) in active <==>
        (connectionId, queryId, docId) in AssociationsOfDocument(active, docId);
      assert (connectionId, queryId, docId) in AssociationsFor(
        connections, docId, QueryIds(matched)) <==>
        queryId in QueryIds(matched) && queryId in connections.Keys &&
          connectionId in connections[queryId];
    }
  }

  lemma UpdatedAssociationProjectionExact(active: set<(int, int, int)>,
      connections: map<int, set<int>>, docId: int, matched: seq<int>,
      connectionId: int)
    ensures ActiveQueries(
      ReplaceDocumentAssociations(active, connections, docId, matched),
      connectionId, docId) == WatchedQueries(connectionId, matched, connections)
  {
    forall queryId: int
      ensures queryId in ActiveQueries(
        ReplaceDocumentAssociations(active, connections, docId, matched),
        connectionId, docId) <==> queryId in WatchedQueries(connectionId, matched, connections)
    {
      assert (connectionId, queryId, docId) in
        ReplaceDocumentAssociations(active, connections, docId, matched) <==>
        (connectionId, queryId, docId) in
          AssociationsFor(connections, docId, QueryIds(matched));
    }
  }

  lemma FreshOutboxDisjoint(state: ServiceState, delta: map<(nat, int, int), WireEvent>,
      sequence: nat)
    requires sequence > state.lastSequence
    requires forall key: (nat, int, int) :: key in state.outbox.Keys ==> key.0 <= state.lastSequence
    requires forall key: (nat, int, int) :: key in delta.Keys ==> key.0 == sequence
    ensures state.outbox.Keys * delta.Keys == {}
  {
    forall key: (nat, int, int) | key in state.outbox.Keys
      ensures key !in delta.Keys
    {
      assert key.0 <= state.lastSequence;
      assert key.0 != sequence;
    }
  }

  ghost method {:isolate_assertions} CommitProjectedChange(result: Result,
      connections: map<int, set<int>>, state: ServiceState, sequence: nat,
      oldHasTimestamp: bool, oldTimestamp: int,
      newHasTimestamp: bool, newTimestamp: int)
      returns (next: ServiceState, events: map<int, EventKind>)
    requires !result.hasOld ==> result.matchedOld == []
    requires !result.hasNew ==> result.matchedNew == []
    requires AssociationsOfDocument(state.active, result.docId) ==
      AssociationsFor(connections, result.docId, QueryIds(result.matchedOld))
    requires sequence > state.lastSequence
    requires forall key: (nat, int, int) :: key in state.outbox.Keys ==> key.0 <= state.lastSequence
    modifies {}
    ensures events == ProjectEvents(result, connections)
    ensures next.lastSequence == sequence
    ensures next.active == ReplaceDocumentAssociations(
      state.active, connections, result.docId, result.matchedNew)
    ensures next.outbox == state.outbox +
      WireOutboxDelta(result, connections, sequence,
        oldHasTimestamp, oldTimestamp, newHasTimestamp, newTimestamp)
    ensures AssociationsOfDocument(next.active, result.docId) ==
      AssociationsFor(connections, result.docId, QueryIds(result.matchedNew))
    ensures forall connectionId: int ::
      connectionId in AllConnections(connections) ==>
        ActiveQueries(state.active, connectionId, result.docId) ==
          WatchedQueries(connectionId, result.matchedOld, connections) &&
        ActiveQueries(next.active, connectionId, result.docId) ==
          WatchedQueries(connectionId, result.matchedNew, connections)
    ensures forall connectionId: int ::
      connectionId in AllConnections(connections) ==>
        RefCount(connectionId, result.matchedOld, connections) ==
          |ActiveQueries(state.active, connectionId, result.docId)| &&
        RefCount(connectionId, result.matchedNew, connections) ==
          |ActiveQueries(next.active, connectionId, result.docId)|
    ensures forall key: (nat, int, int) ::
      key in next.outbox.Keys && key.0 == sequence ==>
        key.2 == result.docId &&
        key.1 in events.Keys && events[key.1] != NoEvent &&
        next.outbox[key].kind == events[key.1]
  {
    events := ProjectEvents(result, connections);
    ghost var delta := WireOutboxDelta(result, connections, sequence,
      oldHasTimestamp, oldTimestamp, newHasTimestamp, newTimestamp);
    FreshOutboxDisjoint(state, delta, sequence);
    next := ServiceState(
      ReplaceDocumentAssociations(state.active, connections,
        result.docId, result.matchedNew),
      state.outbox + delta,
      sequence);
    forall connectionId: int | connectionId in AllConnections(connections)
      ensures ActiveQueries(state.active, connectionId, result.docId) ==
        WatchedQueries(connectionId, result.matchedOld, connections)
      ensures ActiveQueries(next.active, connectionId, result.docId) ==
        WatchedQueries(connectionId, result.matchedNew, connections)
    {
      AssociationProjectionExact(state.active, connections,
        result.docId, result.matchedOld, connectionId);
      UpdatedAssociationProjectionExact(state.active, connections,
        result.docId, result.matchedNew, connectionId);
    }
  }

  method {:isolate_assertions} EngineCommitToOutbox(engine: Engine,
      state: ServiceState, connections: map<int, set<int>>, sequence: nat,
      id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int,
      oldHasTimestamp: bool, oldTimestamp: int,
      newHasTimestamp: bool, newTimestamp: int)
      returns (result: Result, ghost next: ServiceState,
        ghost events: map<int, EventKind>)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires connections.Keys <= EntryIdsOf(engine.ranges.queryIndex.Entries())
    requires AssociationsOfDocument(state.active, id) ==
      AssociationsFor(connections, id, EngineMatches(engine, hasOld, oldScore, id))
    requires hasOld ==> (oldScore, id) in PairsOf(engine.ranges.docs.Entries())
    requires !hasOld ==>
      (forall pair: (int, int) :: pair in PairsOf(engine.ranges.docs.Entries()) ==>
        pair.1 != id)
    requires hasOld && !(hasNew && oldScore == newScore) ==>
      engine.ranges.UpdateReady(oldScore, id, true) &&
      (oldScore, id) in PairsOf(engine.ranges.docs.Entries())
    requires hasNew && !(hasOld && oldScore == newScore) ==>
      (newScore, id) !in PairsOf(engine.ranges.docs.Entries())
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    requires sequence > state.lastSequence
    requires forall key: (nat, int, int) :: key in state.outbox.Keys ==> key.0 <= state.lastSequence
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots, engine.ranges.docs.Repr,
      engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
    ensures next.lastSequence == sequence
    ensures events == ProjectEvents(result, connections)
    ensures AssociationsOfDocument(next.active, id) ==
      AssociationsFor(connections, id, QueryIds(result.matchedNew))
    ensures forall connectionId: int ::
      connectionId in AllConnections(connections) ==>
        events[connectionId] == ProjectKind(result, connectionId, connections)
    ensures forall key: (nat, int, int) ::
      key in next.outbox.Keys && key.0 == sequence ==>
        key.2 == id && key.1 in events.Keys &&
        events[key.1] != NoEvent && next.outbox[key].kind == events[key.1]
  {
    ghost var beforeMatches := EngineMatches(engine, hasOld, oldScore, id);
    result, events := ChangeAndProject(
      engine, id, hasOld, oldScore, hasNew, newScore, connections);
    assert QueryIds(result.matchedOld) == beforeMatches;
    var changed, committedEvents := CommitProjectedChange(
      result, connections, state, sequence,
      oldHasTimestamp, oldTimestamp, newHasTimestamp, newTimestamp);
    next := changed;
    events := committedEvents;
  }

}
