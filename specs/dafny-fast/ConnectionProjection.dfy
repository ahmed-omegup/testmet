include "Engine.dfy"

module FastConnectionProjection {
  import opened FastEngine
  import opened FastIndexes
  import opened FastIndexSpec

  datatype EventKind = NoEvent | Added | Updated | Removed

  ghost function QueryIds(ids: seq<int>): set<int> {
    set id: int | id in ids
  }

  ghost function WatchedQueries(connectionId: int, matched: seq<int>,
      queryConnections: map<int, set<int>>): set<int> {
    set queryId: int | queryId in QueryIds(matched) &&
      queryId in queryConnections && connectionId in queryConnections[queryId]
  }

  ghost function RefCount(connectionId: int, matched: seq<int>,
      queryConnections: map<int, set<int>>): nat {
    |WatchedQueries(connectionId, matched, queryConnections)|
  }

  ghost function AllConnections(queryConnections: map<int, set<int>>): set<int> {
    set queryId: int, connectionId: int |
      queryId in queryConnections.Keys && connectionId in queryConnections[queryId]
    :: connectionId
  }

  lemma ConnectionIsInAllConnections(queryConnections: map<int, set<int>>,
      queryId: int, connectionId: int)
    requires queryId in queryConnections.Keys
    requires connectionId in queryConnections[queryId]
    ensures connectionId in AllConnections(queryConnections)
  {
  }

  ghost function ProjectKind(result: Result, connectionId: int,
      queryConnections: map<int, set<int>>): EventKind {
    var before := RefCount(connectionId, result.matchedOld, queryConnections);
    var after := RefCount(connectionId, result.matchedNew, queryConnections);
    if before == 0 && after > 0 then Added
    else if before > 0 && after > 0 then Updated
    else if before > 0 then Removed
    else NoEvent
  }

  ghost function ProjectEvents(result: Result, queryConnections: map<int, set<int>>):
      map<int, EventKind> {
    map connectionId: int | connectionId in AllConnections(queryConnections)
    :: ProjectKind(result, connectionId, queryConnections)
  }

  lemma RefCountPositiveExactlyWhenWatched(connectionId: int, matched: seq<int>,
      queryConnections: map<int, set<int>>)
    ensures RefCount(connectionId, matched, queryConnections) > 0 <==>
      WatchedQueries(connectionId, matched, queryConnections) != {}
  {
  }

  lemma ProjectKindIsExact(result: Result, connectionId: int,
      queryConnections: map<int, set<int>>)
    ensures ProjectKind(result, connectionId, queryConnections) == Added <==>
      RefCount(connectionId, result.matchedOld, queryConnections) == 0 &&
      RefCount(connectionId, result.matchedNew, queryConnections) > 0
    ensures ProjectKind(result, connectionId, queryConnections) == Updated <==>
      RefCount(connectionId, result.matchedOld, queryConnections) > 0 &&
      RefCount(connectionId, result.matchedNew, queryConnections) > 0
    ensures ProjectKind(result, connectionId, queryConnections) == Removed <==>
      RefCount(connectionId, result.matchedOld, queryConnections) > 0 &&
      RefCount(connectionId, result.matchedNew, queryConnections) == 0
    ensures ProjectKind(result, connectionId, queryConnections) == NoEvent <==>
      RefCount(connectionId, result.matchedOld, queryConnections) == 0 &&
      RefCount(connectionId, result.matchedNew, queryConnections) == 0
  {
  }

  lemma ProjectEventsAreUniquePerConnection(result: Result,
      queryConnections: map<int, set<int>>)
    ensures forall connectionId: int ::
      connectionId in ProjectEvents(result, queryConnections).Keys ==>
      ProjectEvents(result, queryConnections)[connectionId] ==
        ProjectKind(result, connectionId, queryConnections)
  {
    forall connectionId: int |
      connectionId in ProjectEvents(result, queryConnections).Keys
      ensures ProjectEvents(result, queryConnections)[connectionId] ==
        ProjectKind(result, connectionId, queryConnections)
    {
      assert connectionId in AllConnections(queryConnections);
    }
  }

  method ChangeAndProject(engine: Engine, id: int, hasOld: bool, oldScore: int,
      hasNew: bool, newScore: int, queryConnections: map<int, set<int>>)
      returns (result: Result, ghost events: map<int, EventKind>)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires queryConnections.Keys <= EntryIdsOf(engine.ranges.queryIndex.Entries())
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
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots, engine.ranges.docs.Repr,
      engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
    ensures engine.TableIndexConsistent()
    ensures result.docId == id
    ensures result.hasOld == hasOld && result.oldScore == oldScore
    ensures result.hasNew == hasNew && result.newScore == newScore
    ensures events == ProjectEvents(result, queryConnections)
    ensures events.Keys == AllConnections(queryConnections)
    ensures !hasOld ==> result.matchedOld == []
    ensures forall queryId: int :: queryId in result.matchedOld <==>
      hasOld && (exists entry: IndexEntry ::
        entry in old(engine.ranges.queryIndex.Entries()) &&
        entry.id == queryId &&
        EntryMatches(entry, oldScore,
          EntriesBeforeRank(old(engine.ranges.docs.Entries()), oldScore, true, id)))
    ensures !hasNew ==> result.matchedNew == []
    ensures !hasOld && hasNew ==>
      (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry ::
          entry in old(engine.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore,
            EntriesBeforeRank(old(engine.ranges.docs.Entries()), newScore, true, id)))
    ensures hasOld && hasNew && oldScore != newScore ==>
      (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry ::
          entry in old(engine.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
            EntriesBeforeRank(old(engine.ranges.docs.Entries()), newScore, true, id) -
              (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0)))
    ensures hasOld && hasNew && oldScore == newScore ==>
      result.matchedNew == result.matchedOld
    ensures forall connectionId: int ::
      connectionId in AllConnections(queryConnections) ==>
      events[connectionId] == ProjectKind(result, connectionId, queryConnections)
  {
    result := engine.Change(id, hasOld, oldScore, hasNew, newScore);
    events := ProjectEvents(result, queryConnections);
  }

  method InsertUpdateDeleteProjection()
  {
    var subscriptions := map[10 := {1}, 11 := {1, 2}];
    var insert := Result(7, false, 0, true, 20, [], [10, 11], [], []);
    assert QueryIds(insert.matchedNew) == {10, 11};
    assert WatchedQueries(1, insert.matchedNew, subscriptions) == {10, 11};
    assert WatchedQueries(2, insert.matchedNew, subscriptions) == {11};
    assert RefCount(1, insert.matchedOld, subscriptions) == 0;
    assert RefCount(1, insert.matchedNew, subscriptions) == 2;
    assert ProjectKind(insert, 1, subscriptions) == Added;
    assert ProjectEvents(insert, subscriptions)[1] == Added;
    assert ProjectEvents(insert, subscriptions)[2] == Added;

    var update := Result(7, true, 20, true, 25, [10, 11], [10], [], []);
    assert WatchedQueries(1, update.matchedNew, subscriptions) == {10};
    assert WatchedQueries(2, update.matchedNew, subscriptions) == {};
    assert RefCount(1, update.matchedOld, subscriptions) == 2;
    assert RefCount(1, update.matchedNew, subscriptions) == 1;
    assert ProjectKind(update, 1, subscriptions) == Updated;
    assert ProjectKind(update, 2, subscriptions) == Removed;
    assert ProjectEvents(update, subscriptions)[1] == Updated;
    assert ProjectEvents(update, subscriptions)[2] == Removed;

    var delete := Result(7, true, 25, false, 0, [10], [], [], []);
    assert ProjectKind(delete, 1, subscriptions) == Removed;
    assert ProjectKind(delete, 2, subscriptions) == NoEvent;
  }

  method EngineChangeProducesConnectionEvent(engine: Engine)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires engine.ranges.UpdateReady(20, 7, true)
    requires engine.ranges.docs.Entries() == [(20, 7)]
    requires engine.ranges.queryIndex.Entries() == {IndexEntry(1, 0, 100, 2)}
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots, engine.ranges.docs.Repr,
      engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
  {
    var subscriptions: map<int, set<int>> := map[1 := {42}];
    assert 1 in subscriptions.Keys && 42 in subscriptions[1];
    ConnectionIsInAllConnections(subscriptions, 1, 42);
    assert subscriptions.Keys <= EntryIdsOf(engine.ranges.queryIndex.Entries());
    assert EntriesBeforeRank(engine.ranges.docs.Entries(), 20, true, 7) == 0;
    assert EntriesBeforeRank(engine.ranges.docs.Entries(), 25, true, 7) == 1;
    assert EntryBeforeRank((20, 7), 25, true, 7);
    assert EntryMatches(IndexEntry(1, 0, 100, 2), 20, 0);
    assert EntryMatches(ShiftEntry(IndexEntry(1, 0, 100, 2), 20, -1), 25, 0);
    var updated, events :=
      ChangeAndProject(engine, 7, true, 20, true, 25, subscriptions);
    assert QueryIds(updated.matchedOld) == {1};
    assert QueryIds(updated.matchedNew) == {1};
    assert WatchedQueries(42, updated.matchedOld, subscriptions) == {1};
    assert WatchedQueries(42, updated.matchedNew, subscriptions) == {1};
    assert RefCount(42, updated.matchedOld, subscriptions) == 1;
    assert RefCount(42, updated.matchedNew, subscriptions) == 1;
    assert ProjectKind(updated, 42, subscriptions) == Updated;
    assert 42 in events.Keys;
    assert events[42] == ProjectKind(updated, 42, subscriptions);
    assert events[42] == Updated;
  }

  method {:isolate_assertions} QueryCreatedThenInsertReachesConnection(engine: Engine)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent() && engine.ranges.RegistryValid()
    requires engine.ranges.docs.Entries() == [] && engine.ranges.queryIndex.Entries() == {}
    requires engine.ranges.nextId !in EntryIdsOf(engine.ranges.queryIndex.Entries())
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots, engine.ranges, engine.ranges.queries,
      engine.ranges.docs.Repr, engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
  {
    var queryId, initial := engine.AddQuery(0, 100, 1);
    var subscriptions := map[queryId := {42}];
    assert subscriptions.Keys <= EntryIdsOf(engine.ranges.queryIndex.Entries());
    assert engine.ranges.queryIndex.Entries() == {IndexEntry(queryId, 0, 100, 1)};
    assert EntriesBeforeRank(engine.ranges.docs.Entries(), 20, true, 7) == 0;
    assert EntryMatches(IndexEntry(queryId, 0, 100, 1), 20, 0);
    var inserted, events :=
      ChangeAndProject(engine, 7, false, 0, true, 20, subscriptions);
    assert inserted.matchedOld == [];
    assert queryId in inserted.matchedNew;
    assert RefCount(42, inserted.matchedOld, subscriptions) == 0;
    assert queryId in WatchedQueries(42, inserted.matchedNew, subscriptions);
    assert WatchedQueries(42, inserted.matchedNew, subscriptions) != {};
    RefCountPositiveExactlyWhenWatched(42, inserted.matchedNew, subscriptions);
    assert RefCount(42, inserted.matchedNew, subscriptions) > 0;
    assert ProjectKind(inserted, 42, subscriptions) == Added;
    assert 42 in events.Keys && events[42] == Added;
  }

  method QueryCreatedThenInsertLifecycle()
  {
    var engine := new Engine(1, 1);
    QueryCreatedThenInsertReachesConnection(engine);
  }
}
