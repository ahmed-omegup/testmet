module FastRetrievalWorker {
  ghost predicate UniqueQueryIds(ids: seq<int>) {
    forall left, right :: 0 <= left < right < |ids| ==> ids[left] != ids[right]
  }

  lemma SubsetsRemainDisjoint<T>(left: set<T>, right: set<T>, oldLeft: set<T>, oldRight: set<T>)
    requires left <= oldLeft && right <= oldRight && oldLeft !! oldRight
    ensures left !! right
  {
  }

  lemma QuerySetAfterAdd(ids: seq<int>, queryId: int)
    ensures var result := if queryId in ids then ids else ids + [queryId];
      (set query: int | query in result :: query) == (set query: int | query in ids :: query) + {queryId}
  {
    ghost var result := if queryId in ids then ids else ids + [queryId];
    ghost var before := set item: int | item in ids :: item;
    ghost var after := set item: int | item in result :: item;
    forall query: int | query in after
      ensures query in before + {queryId}
    {
      assert query in result;
      assert query in ids || query == queryId;
    }
    forall query: int | query in before + {queryId}
      ensures query in after
    {
      assert query in ids || query == queryId;
      assert query in result;
    }
  }

  lemma SingletonQuerySet(queryId: int)
    ensures (set query: int | query in [queryId] :: query) == {queryId}
  {
    ghost var queries := set query: int | query in [queryId] :: query;
    forall query: int | query in {queryId}
      ensures query in queries
    {
      assert query == queryId;
      assert query in [queryId];
    }
    forall query: int | query in queries
      ensures query in {queryId}
    {
      assert query in [queryId];
    }
  }

  lemma AddingQueryPreservesOthers(before: set<int>, after: set<int>, queryId: int)
    requires after == before + {queryId}
    ensures forall other: int :: other != queryId ==> (other in after <==> other in before)
  {
  }

  lemma RemovingQueryPreservesOthers(before: seq<int>, after: seq<int>, queryId: int)
    requires after == before || (exists index :: (0 <= index < |before| && before[index] == queryId &&
      after == before[..index] + before[index + 1..]))
    ensures forall other: int :: other != queryId ==> (other in after <==> other in before)
  {
    if after != before {
      var index: int :| 0 <= index < |before| && before[index] == queryId &&
        after == before[..index] + before[index + 1..];
      forall other: int | other != queryId
        ensures other in after <==> other in before
      {
        if other in before {
          var position: int :| 0 <= position < |before| && before[position] == other;
          assert position != index;
        }
      }
    }
  }

  lemma RetainedPosition<T>(before: seq<T>, after: seq<T>, removed: nat, previous: nat)
    requires removed < |before| && previous < |before| && previous != removed
    requires after == before[..removed] + before[removed + 1..]
    ensures var current := if previous > removed then previous - 1 else previous;
      current < |after| && after[current] == before[previous]
  {
    if previous < removed {
      assert after[previous] == before[..removed][previous];
    } else {
      assert after[previous - 1] == before[removed + 1..][previous - removed - 1];
    }
  }

  class BatchEntry {
    var docId: int
    var queries: array<int>
    var count: nat

    constructor(docId: int, queryId: int)
      ensures 0 < this.queries.Length && this.count <= this.queries.Length
      ensures this.docId == docId && this.queries[..this.count] == [queryId]
      ensures UniqueQueryIds(this.queries[..this.count])
      ensures fresh(this.queries)
    {
      this.docId := docId;
      var initial := new int[4];
      initial[0] := queryId;
      this.queries := initial;
      this.count := 1;
    }

    method Add(queryId: int)
      requires 0 < this.queries.Length && this.count <= this.queries.Length
      modifies this, this.queries
      ensures 0 < this.queries.Length && this.count <= this.queries.Length
      ensures this.docId == old(this.docId)
      ensures this.queries == old(this.queries) || fresh(this.queries)
      ensures this.queries[..this.count] ==
        (if queryId in old(this.queries[..this.count]) then old(this.queries[..this.count])
         else old(this.queries[..this.count]) + [queryId])
      ensures UniqueQueryIds(old(this.queries[..this.count])) ==> UniqueQueryIds(this.queries[..this.count])
    {
      ghost var before := this.queries[..this.count];
      var index := 0;
      while index < this.count
        invariant 0 <= index <= this.count <= this.queries.Length
        invariant this.docId == old(this.docId)
        invariant 0 < this.queries.Length
        invariant this.queries[..this.count] == before
        invariant queryId !in this.queries[..index]
      {
        if this.queries[index] == queryId { return; }
        index := index + 1;
      }
      if this.count == this.queries.Length {
        var expanded := new int[2 * this.queries.Length];
        index := 0;
        while index < this.count
          invariant 0 <= index <= this.count <= this.queries.Length
          invariant this.docId == old(this.docId)
          invariant 0 < this.queries.Length && expanded.Length == 2 * this.queries.Length
          invariant this.queries[..this.count] == before
          invariant expanded[..index] == before[..index]
        {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      this.queries[this.count] := queryId;
      this.count := this.count + 1;
    }

    method {:isolate_assertions} Remove(queryId: int) returns (removed: bool)
      requires this.count <= this.queries.Length
      modifies this, this.queries
      ensures this.queries == old(this.queries) && this.count <= this.queries.Length
      ensures this.docId == old(this.docId)
      ensures removed <==> queryId in old(this.queries[..this.count])
      ensures !removed ==> this.queries[..this.count] == old(this.queries[..this.count])
      ensures removed ==> exists index ::
        0 <= index < |old(this.queries[..this.count])| &&
        old(this.queries[..this.count])[index] == queryId &&
        queryId !in old(this.queries[..this.count])[..index] &&
        this.queries[..this.count] == old(this.queries[..this.count])[..index] + old(this.queries[..this.count])[index + 1..]
      ensures UniqueQueryIds(old(this.queries[..this.count])) ==> UniqueQueryIds(this.queries[..this.count])
    {
      ghost var before := this.queries[..this.count];
      var index := 0;
      while index < this.count && this.queries[index] != queryId
        invariant 0 <= index <= this.count <= this.queries.Length
        invariant this.queries[..this.count] == before
        invariant queryId !in before[..index]
      { index := index + 1; }
      removed := index < this.count;
      if !removed { return; }
      ghost var foundIndex := index;
      while index + 1 < this.count
        invariant 0 <= foundIndex <= index < this.count <= this.queries.Length
        invariant this.queries == old(this.queries)
        invariant |before| == this.count && before[foundIndex] == queryId
        invariant queryId !in before[..foundIndex]
        invariant this.queries[..foundIndex] == before[..foundIndex]
        invariant this.queries[foundIndex..index] == before[foundIndex + 1..index + 1]
        invariant this.queries[index..this.count] == before[index..]
        modifies this.queries
      {
        ghost var prefix := this.queries[foundIndex..index];
        ghost var suffix := this.queries[index + 1..this.count];
        assert suffix == before[index + 1..];
        assert this.queries[index + 1] == before[index + 1];
        this.queries[index] := this.queries[index + 1];
        assert this.queries[foundIndex..index + 1] == prefix + [before[index + 1]];
        assert this.queries[index + 1..this.count] == suffix;
        assert before[foundIndex + 1..index + 2] == before[foundIndex + 1..index + 1] + [before[index + 1]];
        index := index + 1;
      }
      assert index + 1 == this.count;
      assert this.queries[..index] == this.queries[..foundIndex] + this.queries[foundIndex..index];
      assert before[foundIndex + 1..] == before[foundIndex + 1..index + 1];
      this.count := this.count - 1;
      assert before == old(this.queries[..this.count]);
      assert before[foundIndex] == queryId && queryId !in before[..foundIndex];
      assert this.queries[..this.count] == before[..foundIndex] + before[foundIndex + 1..];
    }
  }

  twostate lemma {:isolate_assertions} UnchangedEntryQueries(entry: BatchEntry)
    requires unchanged(entry, old(entry.queries))
    requires 0 <= entry.count <= entry.queries.Length
    requires 0 <= old(entry.count) <= old(entry.queries.Length)
    ensures entry.docId == old(entry.docId)
    ensures entry.count == old(entry.count)
    ensures entry.queries == old(entry.queries)
    ensures entry.queries[..entry.count] == old(entry.queries[..entry.count])
  {
  }

  class Batch {
    var entries: array<BatchEntry?>
    var count: nat

    ghost function EntryObjects(): set<BatchEntry>
      reads this, this.entries
    {
      set entry: BatchEntry | entry in this.entries[..(if this.count <= this.entries.Length then this.count else this.entries.Length)] :: entry
    }

    ghost function QueryArrays(): set<array<int>>
      reads this, this.entries, this.EntryObjects()
    {
      set entry: BatchEntry | entry in this.EntryObjects() :: entry.queries
    }

    ghost predicate Valid()
      reads this, this.entries, this.entries[..(if this.count <= this.entries.Length then this.count else this.entries.Length)]
      reads set position: int | 0 <= position < this.count && position < this.entries.Length && this.entries[position] != null :: this.entries[position].queries
    {
      0 < this.entries.Length && this.count <= this.entries.Length &&
      (forall position :: 0 <= position < this.count ==>
        this.entries[position] != null &&
        0 < this.entries[position].count <= this.entries[position].queries.Length &&
        0 < this.entries[position].queries.Length &&
        UniqueQueryIds(this.entries[position].queries[..this.entries[position].count])) &&
      (forall left, right :: 0 <= left < right < this.count ==>
        this.entries[left].docId != this.entries[right].docId &&
        this.entries[left].queries != this.entries[right].queries)
    }

    ghost predicate ValidExceptEmpty(excluded: nat)
      reads this, this.entries, this.entries[..]
      reads set position: int | 0 <= position < this.entries.Length && this.entries[position] != null :: this.entries[position].queries
    {
      0 < this.entries.Length && this.count <= this.entries.Length &&
      (forall position :: 0 <= position < this.count ==>
        this.entries[position] != null &&
        (position == excluded || 0 < this.entries[position].count) &&
        this.entries[position].count <= this.entries[position].queries.Length &&
        0 < this.entries[position].queries.Length &&
        UniqueQueryIds(this.entries[position].queries[..this.entries[position].count])) &&
      (forall left, right :: 0 <= left < right < this.count ==>
        this.entries[left].docId != this.entries[right].docId &&
        this.entries[left].queries != this.entries[right].queries)
    }

    ghost predicate ArrayContains(docId: int, queryId: int)
      requires this.Valid()
      reads this, this.entries, this.entries[..]
      reads set position: int | 0 <= position < this.entries.Length && this.entries[position] != null :: this.entries[position].queries
    {
      exists position :: 0 <= position < this.count && this.entries[position] != null &&
        this.entries[position].docId == docId && queryId in this.entries[position].queries[..this.entries[position].count]
    }

    ghost function Snapshot(): map<int, set<int>>
      requires this.Valid()
      reads this, this.entries, this.entries[..this.count]
      reads set position: int | 0 <= position < this.count && this.entries[position] != null :: this.entries[position].queries
    {
      map position: int | 0 <= position < this.count ::
        this.entries[position].docId :=
          set query: int | query in this.entries[position].queries[..this.entries[position].count] :: query
    }

    lemma SnapshotContains(docId: int, queryId: int)
      requires this.Valid()
      ensures this.ArrayContains(docId, queryId) <==>
        (docId in this.Snapshot() && queryId in this.Snapshot()[docId])
    {
    }

    lemma SnapshotAt(position: nat)
      requires this.Valid() && position < this.count
      ensures this.entries[position].docId in this.Snapshot()
      ensures this.Snapshot()[this.entries[position].docId] ==
        (set query: int | query in this.entries[position].queries[..this.entries[position].count] :: query)
    {
    }

    twostate lemma {:isolate_assertions} SnapshotUnchanged()
      requires old(this.Valid()) && this.Valid()
      requires this.entries == old(this.entries)
      requires unchanged(this, old(this.entries))
      requires forall position :: 0 <= position < this.count ==>
        unchanged(old(this.entries[position]), old(this.entries[position].queries))
      ensures this.Snapshot() == old(this.Snapshot())
    {
    }

    ghost predicate Contains(docId: int, queryId: int)
      requires this.Valid()
      reads this, this.entries, this.entries[..]
      reads set position: int | 0 <= position < this.entries.Length && this.entries[position] != null :: this.entries[position].queries
    {
      docId in this.Snapshot() && queryId in this.Snapshot()[docId]
    }

    twostate lemma {:isolate_assertions} PreserveAssociationForward(docId: int, queryId: int)
      requires old(this.Valid()) && this.Valid()
      requires old(this.Contains(docId, queryId))
      requires forall previous :: 0 <= previous < old(this.count) && old(this.entries[previous].docId) == docId ==>
        exists current :: 0 <= current < this.count && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries))
      ensures this.Contains(docId, queryId)
    {
      var previous: int :| 0 <= previous < old(this.count) &&
        old(this.entries[previous].docId) == docId &&
        queryId in old(this.entries[previous].queries[..this.entries[previous].count]);
      var current: int :| 0 <= current < this.count && this.entries[current] == old(this.entries[previous]) &&
        unchanged(old(this.entries[previous]), old(this.entries[previous].queries));
      UnchangedEntryQueries(this.entries[current]);
      assert this.ArrayContains(docId, queryId);
      this.SnapshotContains(docId, queryId);
    }

    twostate lemma {:isolate_assertions} PreserveAssociationBackward(docId: int, queryId: int)
      requires old(this.Valid()) && this.Valid()
      requires this.Contains(docId, queryId)
      requires forall current :: 0 <= current < this.count && this.entries[current].docId == docId ==>
        exists previous :: 0 <= previous < old(this.count) && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries))
      ensures old(this.Contains(docId, queryId))
    {
      this.SnapshotContains(docId, queryId);
      var current: int :| 0 <= current < this.count && this.entries[current].docId == docId &&
        queryId in this.entries[current].queries[..this.entries[current].count];
      var previous: int :| 0 <= previous < old(this.count) && this.entries[current] == old(this.entries[previous]) &&
        unchanged(old(this.entries[previous]), old(this.entries[previous].queries));
      UnchangedEntryQueries(this.entries[current]);
      assert old(this.ArrayContains(docId, queryId));
    }

    twostate lemma {:isolate_assertions} PreserveOtherAssociations(changedDoc: int)
      requires old(this.Valid()) && this.Valid()
      requires forall previous :: 0 <= previous < old(this.count) && old(this.entries[previous].docId) != changedDoc ==>
        exists current :: 0 <= current < this.count && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries))
      requires forall current :: 0 <= current < this.count && this.entries[current].docId != changedDoc ==>
        exists previous :: 0 <= previous < old(this.count) && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries))
      ensures forall otherDoc: int, otherQuery: int :: otherDoc != changedDoc ==>
        (this.Contains(otherDoc, otherQuery) <==> old(this.Contains(otherDoc, otherQuery)))
    {
      forall otherDoc: int, otherQuery: int | otherDoc != changedDoc
        ensures this.Contains(otherDoc, otherQuery) <==> old(this.Contains(otherDoc, otherQuery))
      {
        if old(this.Contains(otherDoc, otherQuery)) {
          this.PreserveAssociationForward(otherDoc, otherQuery);
        }
        if this.Contains(otherDoc, otherQuery) {
          this.PreserveAssociationBackward(otherDoc, otherQuery);
        }
      }
    }

    constructor()
      ensures this.count == 0 && this.entries.Length > 0
      ensures fresh(this.entries)
      ensures this.Valid()
      ensures this.EntryObjects() == {} && this.QueryArrays() == {}
    {
      this.entries := new BatchEntry?[8];
      this.count := 0;
    }

    method Find(docId: int) returns (found: bool, index: nat)
      requires this.count <= this.entries.Length
      requires forall position :: 0 <= position < this.count ==> this.entries[position] != null
      ensures index <= this.count
      ensures found <==> index < this.count
      ensures found ==> this.entries[index] != null && this.entries[index].docId == docId
      ensures forall position :: 0 <= position < index ==> this.entries[position] != null && this.entries[position].docId != docId
    {
      index := 0;
      while index < this.count && this.entries[index].docId != docId
        invariant 0 <= index <= this.count <= this.entries.Length
        invariant forall position :: 0 <= position < this.count ==> this.entries[position] != null
        invariant forall position :: 0 <= position < index ==> this.entries[position] != null && this.entries[position].docId != docId
      { index := index + 1; }
      found := index < this.count;
    }

    method HasDoc(docId: int) returns (present: bool)
      requires this.Valid()
      ensures present <==> docId in this.Snapshot()
    {
      var found, index := this.Find(docId);
      present := found;
    }

    method {:isolate_assertions} {:timeLimitMultiplier 5} Register(docId: int, queryId: int)
      requires this.Valid()
      modifies this, this.entries, this.entries[..this.count]
      modifies set position: int | 0 <= position < this.count && this.entries[position] != null :: this.entries[position].queries
      ensures this.Valid()
      ensures this.entries == old(this.entries) || fresh(this.entries)
      ensures fresh(this.EntryObjects() - old(this.EntryObjects()))
      ensures fresh(this.QueryArrays() - old(this.QueryArrays()))
      ensures forall entry :: entry in this.EntryObjects() ==> entry in old(this.EntryObjects()) || fresh(entry)
      ensures forall queries :: queries in this.QueryArrays() ==> queries in old(this.QueryArrays()) || fresh(queries)
      ensures exists position :: (0 <= position < this.count && this.entries[position] != null &&
        this.entries[position].docId == docId && queryId in this.entries[position].queries[..this.entries[position].count])
      ensures forall otherDoc: int, otherQuery: int :: otherDoc != docId ==>
        (this.Contains(otherDoc, otherQuery) <==> old(this.Contains(otherDoc, otherQuery)))
      ensures forall otherQuery: int :: otherQuery != queryId ==>
        (this.Contains(docId, otherQuery) <==> old(this.Contains(docId, otherQuery)))
    {
      ghost var beforeSnapshot := this.Snapshot();
      var found, index := this.Find(docId);
      if found {
        this.SnapshotAt(index);
        ghost var beforeQueries := this.entries[index].queries[..this.entries[index].count];
        assert this.entries[index].docId == docId;
        assert beforeSnapshot[docId] == (set query: int | query in beforeQueries :: query);
        this.entries[index].Add(queryId);
        assert this.entries[..this.count] == old(this.entries[..this.count]);
        assert forall position :: 0 <= position < this.count && position != index ==>
          unchanged(this.entries[position], this.entries[position].queries);
        forall position | 0 <= position < this.count
          ensures this.entries[position].queries in old(this.QueryArrays()) || fresh(this.entries[position].queries)
        {
          if position != index {
            assert this.entries[position] == old(this.entries[position]);
            assert this.entries[position].queries == old(this.entries[position].queries);
          }
        }
        assert fresh(this.QueryArrays() - old(this.QueryArrays()));
        assert this.Valid();
        this.SnapshotAt(index);
        assert this.entries[index].docId == docId;
        assert this.Snapshot()[docId] == (set query: int | query in this.entries[index].queries[..this.entries[index].count] :: query);
        assert this.entries[index].queries[..this.entries[index].count] ==
          (if queryId in beforeQueries then beforeQueries else beforeQueries + [queryId]);
        QuerySetAfterAdd(beforeQueries, queryId);
        assert this.Snapshot()[docId] == beforeSnapshot[docId] + {queryId};
        AddingQueryPreservesOthers(beforeSnapshot[docId], this.Snapshot()[docId], queryId);
        assert forall otherQuery: int :: otherQuery != queryId ==>
          (this.Contains(docId, otherQuery) <==> old(this.Contains(docId, otherQuery)));
        this.PreserveOtherAssociations(docId);
        return;
      }
      assert forall position :: 0 <= position < this.count ==> this.entries[position].docId != docId;
      assert docId !in beforeSnapshot;
      if this.count == this.entries.Length {
        var expanded := new BatchEntry?[2 * this.entries.Length];
        index := 0;
        while index < this.count
          invariant 0 <= index <= this.count <= this.entries.Length
          invariant this.Valid()
          invariant expanded.Length == 2 * this.entries.Length
          invariant expanded[..index] == this.entries[..index]
          modifies expanded
        {
          expanded[index] := this.entries[index];
          index := index + 1;
        }
        this.entries := expanded;
      }
      assert this.entries[..this.count] == old(this.entries[..this.count]);
      assert forall position :: 0 <= position < this.count ==> this.entries[position].docId != docId;
      this.entries[this.count] := new BatchEntry(docId, queryId);
      this.count := this.count + 1;
      assert this.entries[..this.count - 1] == old(this.entries[..this.count]);
      assert forall position :: 0 <= position < old(this.count) ==>
        unchanged(old(this.entries[position]), old(this.entries[position].queries));
      forall position | 0 <= position < this.count
        ensures this.entries[position] != null &&
          0 < this.entries[position].count <= this.entries[position].queries.Length &&
          0 < this.entries[position].queries.Length &&
          UniqueQueryIds(this.entries[position].queries[..this.entries[position].count])
      {
        if position < old(this.count) {
          assert this.entries[position] == old(this.entries[position]);
        }
      }
      forall left, right | 0 <= left < right < this.count
        ensures this.entries[left].docId != this.entries[right].docId &&
          this.entries[left].queries != this.entries[right].queries
      {
        if right == old(this.count) {
          assert this.entries[left] == old(this.entries[left]);
          assert fresh(this.entries[right]);
          assert fresh(this.entries[right].queries);
        } else {
          assert this.entries[left] == old(this.entries[left]);
          assert this.entries[right] == old(this.entries[right]);
        }
      }
      assert this.Valid();
      this.SnapshotAt(this.count - 1);
      assert this.entries[this.count - 1].docId == docId;
      assert this.entries[this.count - 1].queries[..this.entries[this.count - 1].count] == [queryId];
      forall position | 0 <= position < this.count
        ensures this.entries[position].queries in old(this.QueryArrays()) || fresh(this.entries[position].queries)
      {
        if position < old(this.count) {
          assert this.entries[position] == old(this.entries[position]);
          assert this.entries[position].queries == old(this.entries[position].queries);
        }
      }
      assert fresh(this.QueryArrays() - old(this.QueryArrays()));
      SingletonQuerySet(queryId);
      assert this.Snapshot()[docId] == {queryId};
      assert forall otherQuery: int :: otherQuery != queryId ==>
        (this.Contains(docId, otherQuery) <==> old(this.Contains(docId, otherQuery)));
      this.PreserveOtherAssociations(docId);
    }

    method {:isolate_assertions} RemoveAt(index: nat)
      requires this.count <= this.entries.Length && index < this.count
      modifies this, this.entries
      ensures this.entries == old(this.entries)
      ensures this.count + 1 == old(this.count)
      ensures this.entries[..this.count] == old(this.entries[..this.count])[..index] + old(this.entries[..this.count])[index + 1..]
      ensures this.entries[this.count] == null
      ensures old(this.Valid()) ==> this.Valid()
      ensures old(this.ValidExceptEmpty(index)) ==> this.Valid()
    {
      ghost var before := this.entries[..this.count];
      var next := index;
      while next + 1 < this.count
        invariant 0 <= index <= next < this.count <= this.entries.Length
        invariant this.entries == old(this.entries) && |before| == this.count
        invariant this.entries[..index] == before[..index]
        invariant this.entries[index..next] == before[index + 1..next + 1]
        invariant this.entries[next..this.count] == before[next..]
        modifies this.entries
      {
        ghost var prefix := this.entries[index..next];
        ghost var suffix := this.entries[next + 1..this.count];
        assert suffix == before[next + 1..];
        assert this.entries[next + 1] == before[next + 1];
        this.entries[next] := this.entries[next + 1];
        assert this.entries[index..next + 1] == prefix + [before[next + 1]];
        assert this.entries[next + 1..this.count] == suffix;
        assert before[index + 1..next + 2] == before[index + 1..next + 1] + [before[next + 1]];
        next := next + 1;
      }
      assert next + 1 == this.count;
      assert this.entries[..next] == this.entries[..index] + this.entries[index..next];
      assert before[index + 1..] == before[index + 1..next + 1];
      this.count := this.count - 1;
      assert this.entries[..this.count] == before[..index] + before[index + 1..];
      this.entries[this.count] := null;
      if old(this.Valid()) || old(this.ValidExceptEmpty(index)) {
        forall position | 0 <= position < this.count
          ensures this.entries[position] != null &&
            0 < this.entries[position].count <= this.entries[position].queries.Length &&
            0 < this.entries[position].queries.Length &&
            UniqueQueryIds(this.entries[position].queries[..this.entries[position].count])
        {
          var previous := if position < index then position else position + 1;
          assert 0 <= previous < old(this.count);
          assert this.entries[position] == before[previous] == old(this.entries[previous]);
        }
        forall left, right | 0 <= left < right < this.count
          ensures this.entries[left].docId != this.entries[right].docId &&
            this.entries[left].queries != this.entries[right].queries
        {
          var previousLeft := if left < index then left else left + 1;
          var previousRight := if right < index then right else right + 1;
          assert 0 <= previousLeft < previousRight < old(this.count);
          assert this.entries[left] == before[previousLeft] == old(this.entries[previousLeft]);
          assert this.entries[right] == before[previousRight] == old(this.entries[previousRight]);
        }
      }
    }

    method {:timeLimitMultiplier 5} Resolve(docId: int) returns (removed: bool)
      requires this.count <= this.entries.Length
      requires forall position :: 0 <= position < this.count ==> this.entries[position] != null
      modifies this, this.entries
      ensures this.entries == old(this.entries) && this.count <= this.entries.Length
      ensures forall position :: 0 <= position < this.count ==> this.entries[position] != null
      ensures old(this.Valid()) ==> this.Valid()
      ensures this.count <= old(this.count)
      ensures old(this.Valid()) ==> this.EntryObjects() <= old(this.EntryObjects())
      ensures old(this.Valid()) ==> this.QueryArrays() <= old(this.QueryArrays())
      ensures old(this.Valid()) ==> (removed <==> docId in old(this.Snapshot()))
      ensures old(this.Valid()) && !removed ==> this.Snapshot() == old(this.Snapshot())
      ensures removed <==> exists position :: 0 <= position < old(this.count) && old(this.entries[position]) != null && old(this.entries[position].docId) == docId
      ensures !removed ==> this.entries[..this.count] == old(this.entries[..this.count])
      ensures old(this.Valid()) && removed ==> docId !in this.Snapshot()
      ensures removed ==> (exists position :: (0 <= position < old(this.count) &&
        old(this.entries[position]) != null && old(this.entries[position].docId) == docId &&
        this.entries[..this.count] == old(this.entries[..this.count])[..position] + old(this.entries[..this.count])[position + 1..]))
    {
      var found, index := this.Find(docId);
      removed := found;
      if found {
        ghost var before := this.entries[..this.count];
        this.RemoveAt(index);
        if old(this.Valid()) {
          forall position | 0 <= position < this.count
            ensures this.entries[position].docId != docId
          {
            var previous := if position < index then position else position + 1;
            assert this.entries[position] == before[previous] == old(this.entries[previous]);
            assert previous != index;
          }
          assert docId !in this.Snapshot();
        }
      }
    }

    method {:isolate_assertions} Cancel(docId: int, queryId: int) returns (removed: bool)
      requires this.Valid()
      modifies this, this.entries, this.entries[..this.count]
      modifies set position: int | 0 <= position < this.count && this.entries[position] != null :: this.entries[position].queries
      ensures this.Valid()
      ensures this.entries == old(this.entries)
      ensures this.EntryObjects() <= old(this.EntryObjects())
      ensures this.QueryArrays() <= old(this.QueryArrays())
      ensures removed <==> old(this.Contains(docId, queryId))
      ensures !this.Contains(docId, queryId)
      ensures forall otherDoc: int, otherQuery: int :: otherDoc != docId ==>
        (this.Contains(otherDoc, otherQuery) <==> old(this.Contains(otherDoc, otherQuery)))
      ensures forall otherQuery: int :: otherQuery != queryId ==>
        (this.Contains(docId, otherQuery) <==> old(this.Contains(docId, otherQuery)))
    {
      ghost var beforeSnapshot := this.Snapshot();
      ghost var beforeEntries := this.entries[..this.count];
      assert beforeEntries == old(this.entries[..this.count]);
      var found, index := this.Find(docId);
      removed := false;
      if !found {
        assert docId !in beforeSnapshot;
        return;
      }
      var entry := this.entries[index];
      this.SnapshotAt(index);
      ghost var beforeQueries := entry.queries[..entry.count];
      assert beforeSnapshot[docId] == (set query: int | query in beforeQueries :: query);
      removed := entry.Remove(queryId);
      assert UniqueQueryIds(beforeQueries);
      assert queryId !in entry.queries[..entry.count];
      RemovingQueryPreservesOthers(beforeQueries, entry.queries[..entry.count], queryId);
      assert forall position :: 0 <= position < this.count && position != index ==>
        unchanged(this.entries[position], this.entries[position].queries);
      assert entry.docId == docId;
      assert forall position :: 0 <= position < this.count && position != index ==>
        this.entries[position].docId != docId;
      ghost var removedEntry := removed && entry.count == 0;
      if removed && entry.count == 0 {
        assert this.ValidExceptEmpty(index);
        this.RemoveAt(index);
        assert this.entries[..this.count] == beforeEntries[..index] + beforeEntries[index + 1..];
        forall position | 0 <= position < this.count
          ensures this.entries[position].docId != docId
        {
          var previous := if position < index then position else position + 1;
          assert previous != index;
          assert this.entries[position] == beforeEntries[previous];
        }
        assert forall position :: 0 <= position < this.count ==> this.entries[position].docId != docId;
        assert docId !in this.Snapshot();
        assert !this.Contains(docId, queryId);
      } else {
        assert this.Valid();
        assert this.entries[..this.count] == beforeEntries;
        this.SnapshotAt(index);
        assert this.Snapshot()[docId] == (set query: int | query in entry.queries[..entry.count] :: query);
        assert !this.Contains(docId, queryId);
      }
      forall otherQuery: int | otherQuery != queryId
        ensures this.Contains(docId, otherQuery) <==> old(this.Contains(docId, otherQuery))
      {
        assert (otherQuery in entry.queries[..entry.count]) <==> (otherQuery in beforeQueries);
        if removedEntry {
          assert entry.count == 0;
          assert otherQuery !in beforeQueries;
          assert docId !in this.Snapshot();
        } else {
          assert docId in this.Snapshot();
          assert (otherQuery in this.Snapshot()[docId]) <==> (otherQuery in entry.queries[..entry.count]);
        }
        assert docId in beforeSnapshot;
        assert (otherQuery in beforeSnapshot[docId]) <==> (otherQuery in beforeQueries);
      }
      forall previous | 0 <= previous < old(this.count) && old(this.entries[previous].docId) != docId
        ensures exists current :: (0 <= current < this.count && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries)))
      {
        assert previous != index;
        var current := if removedEntry && previous > index then previous - 1 else previous;
        if removedEntry {
          RetainedPosition(beforeEntries, this.entries[..this.count], index, previous);
        }
        assert 0 <= current < this.count;
        assert this.entries[current] == beforeEntries[previous];
        assert beforeEntries[previous] == old(this.entries[previous]);
        assert unchanged(old(this.entries[previous]), old(this.entries[previous].queries));
      }
      forall current | 0 <= current < this.count && this.entries[current].docId != docId
        ensures exists previous :: (0 <= previous < old(this.count) && this.entries[current] == old(this.entries[previous]) &&
          unchanged(old(this.entries[previous]), old(this.entries[previous].queries)))
      {
        var previous := if removedEntry && current >= index then current + 1 else current;
        assert 0 <= previous < old(this.count) && previous != index;
        if removedEntry {
          RetainedPosition(beforeEntries, this.entries[..this.count], index, previous);
          assert current == (if previous > index then previous - 1 else previous);
        }
        assert this.entries[current] == beforeEntries[previous];
        assert beforeEntries[previous] == old(this.entries[previous]);
        assert unchanged(old(this.entries[previous]), old(this.entries[previous].queries));
      }
      this.PreserveOtherAssociations(docId);
    }
  }

  class RetrievalWorker {
    var pending: Batch
    var processing: Batch
    var pendingNumber: nat
    var processingNumber: nat
    var stopped: bool
    var failures: nat
    var exhausted: bool

    ghost predicate Valid()
      reads this, this.pending, this.processing, this.pending.entries, this.processing.entries
      reads this.pending.entries[..], this.processing.entries[..]
      reads set position: int | 0 <= position < this.pending.entries.Length && this.pending.entries[position] != null :: this.pending.entries[position].queries
      reads set position: int | 0 <= position < this.processing.entries.Length && this.processing.entries[position] != null :: this.processing.entries[position].queries
    {
      this.pending != this.processing && this.pending.entries != this.processing.entries &&
      this.pending.Valid() && this.processing.Valid() &&
      this.pending.EntryObjects() !! this.processing.EntryObjects() &&
      this.pending.QueryArrays() !! this.processing.QueryArrays() &&
      0 < this.pendingNumber &&
      (this.processingNumber == 0 <==> this.processing.count == 0) &&
      (this.processingNumber != 0 ==> this.processingNumber < this.pendingNumber)
    }

    ghost function Footprint(): set<object>
      reads this, this.pending, this.processing, this.pending.entries, this.processing.entries,
        this.pending.entries[..], this.processing.entries[..]
    {
      {this, this.pending, this.processing, this.pending.entries, this.processing.entries} +
      (set entry: BatchEntry | entry in this.pending.entries[..] :: entry) +
      (set entry: BatchEntry | entry in this.processing.entries[..] :: entry) +
      (set entry: BatchEntry | entry in this.pending.entries[..] :: entry.queries) +
      (set entry: BatchEntry | entry in this.processing.entries[..] :: entry.queries)
    }

    ghost function CoreFootprint(): set<object>
      reads this, this.pending, this.processing, this.pending.entries, this.processing.entries,
        this.pending.EntryObjects(), this.processing.EntryObjects()
    {
      {this, this.pending, this.processing, this.pending.entries, this.processing.entries} +
      this.pending.EntryObjects() + this.processing.EntryObjects() +
      this.pending.QueryArrays() + this.processing.QueryArrays()
    }

    lemma CoreInFootprint()
      requires this.Valid()
      ensures this.CoreFootprint() <= this.Footprint()
    {
      forall o: object | o in this.CoreFootprint()
        ensures o in this.Footprint()
      {
        if o in this.pending.EntryObjects() {
          var entry := o as BatchEntry;
          assert entry in this.pending.entries[..];
        } else if o in this.processing.EntryObjects() {
          var entry := o as BatchEntry;
          assert entry in this.processing.entries[..];
        } else if o in this.pending.QueryArrays() {
          var entry :| entry in this.pending.EntryObjects() && entry.queries == o;
          assert entry in this.pending.entries[..];
        } else if o in this.processing.QueryArrays() {
          var entry :| entry in this.processing.EntryObjects() && entry.queries == o;
          assert entry in this.processing.entries[..];
        }
      }
    }

    lemma RegisterWithinCore()
      requires this.Valid()
      ensures this.pending in this.CoreFootprint() && this.pending.entries in this.CoreFootprint()
      ensures forall position: int :: 0 <= position < this.pending.count ==>
        this.pending.entries[position] in this.CoreFootprint() &&
        this.pending.entries[position].queries in this.CoreFootprint()
    {
      forall position: int | 0 <= position < this.pending.count
        ensures this.pending.entries[position] in this.CoreFootprint() &&
          this.pending.entries[position].queries in this.CoreFootprint()
      {
        assert this.pending.entries[position] in this.pending.EntryObjects();
        assert this.pending.entries[position].queries in this.pending.QueryArrays();
      }
    }

    twostate lemma FootprintUnchanged()
      requires old(this.Valid())
      requires unchanged(old(this.Footprint()))
      ensures this.Valid()
      ensures this.Footprint() == old(this.Footprint())
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
    {
      assert this.pending == old(this.pending) && this.processing == old(this.processing);
      assert this.pending.entries == old(this.pending.entries) && this.processing.entries == old(this.processing.entries);
      assert this.pending.entries[..] == old(this.pending.entries[..]);
      assert this.processing.entries[..] == old(this.processing.entries[..]);
      assert forall entry: BatchEntry :: entry in this.pending.entries[..] ==> entry.queries == old(entry.queries);
      assert forall entry: BatchEntry :: entry in this.processing.entries[..] ==> entry.queries == old(entry.queries);
      assert this.Footprint() == old(this.Footprint());
    }

    constructor()
      ensures this.Valid()
      ensures this.pending.count == 0 && this.processing.count == 0
      ensures this.pendingNumber == 1 && this.processingNumber == 0
      ensures !this.stopped && !this.exhausted && this.failures == 0
      ensures fresh(this.pending) && fresh(this.processing)
      ensures fresh(this.pending.entries) && fresh(this.processing.entries)
    {
      this.pending := new Batch();
      this.processing := new Batch();
      this.pendingNumber, this.processingNumber := 1, 0;
      this.stopped, this.exhausted := false, false;
      this.failures := 0;
    }

    method {:isolate_assertions} Register(docId: int, queryId: int) returns (batchNumber: nat)
      requires this.Valid() && !this.stopped && !this.exhausted
      modifies this.pending, this.pending.entries, this.pending.entries[..this.pending.count]
      modifies set position: int | 0 <= position < this.pending.count && this.pending.entries[position] != null :: this.pending.entries[position].queries
      ensures this.Valid()
      ensures this.pending == old(this.pending)
      ensures batchNumber == old(this.pendingNumber)
      ensures this.pendingNumber == old(this.pendingNumber)
      ensures this.processingNumber == old(this.processingNumber)
      ensures this.processing == old(this.processing)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
      ensures forall o: object :: o in this.CoreFootprint() ==> o in old(this.CoreFootprint()) || fresh(o)
      ensures exists position :: (0 <= position < this.pending.count && this.pending.entries[position] != null &&
        this.pending.entries[position].docId == docId && queryId in this.pending.entries[position].queries[..this.pending.entries[position].count])
    {
      this.pending.Register(docId, queryId);
      assert this.pending.Valid();
      assert unchanged(this.processing, this.processing.entries);
      forall position | 0 <= position < this.processing.count
        ensures unchanged(old(this.processing.entries[position]), old(this.processing.entries[position].queries))
      {
        assert old(this.processing.entries[position]) in old(this.processing.EntryObjects());
        assert old(this.processing.entries[position].queries) in old(this.processing.QueryArrays());
        assert old(this.processing.entries[position]) !in old(this.pending.EntryObjects());
        assert old(this.processing.entries[position].queries) !in old(this.pending.QueryArrays());
      }
      assert this.processing.Valid();
      assert this.pending.EntryObjects() !! this.processing.EntryObjects();
      assert this.pending.QueryArrays() !! this.processing.QueryArrays();
      batchNumber := this.pendingNumber;
    }

    method {:isolate_assertions} RegisterAll(docs: seq<int>, queries: seq<int>)
      requires this.Valid() && !this.stopped && !this.exhausted && |docs| == |queries|
      modifies this.Footprint()
      ensures this.Valid()
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
      ensures forall o: object :: o in this.CoreFootprint() ==> o in old(this.Footprint()) || fresh(o)
    {
      this.CoreInFootprint();
      var index := 0;
      while index < |docs|
        invariant this.Valid() && !this.stopped && !this.exhausted
        invariant this.pending == old(this.pending) && this.processing == old(this.processing)
        invariant this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
        invariant forall o: object :: o in this.CoreFootprint() ==> o in old(this.Footprint()) || fresh(o)
      {
        this.RegisterWithinCore();
        var ignored := this.Register(docs[index], queries[index]);
        index := index + 1;
      }
    }

    lemma ResolveWithinCore()
      requires this.Valid()
      ensures this.pending in this.CoreFootprint() && this.processing in this.CoreFootprint()
      ensures this.pending.entries in this.CoreFootprint() && this.processing.entries in this.CoreFootprint()
      ensures forall position: int :: 0 <= position < this.pending.count ==>
        this.pending.entries[position] in this.CoreFootprint() &&
        this.pending.entries[position].queries in this.CoreFootprint()
      ensures forall position: int :: 0 <= position < this.processing.count ==>
        this.processing.entries[position] in this.CoreFootprint() &&
        this.processing.entries[position].queries in this.CoreFootprint()
    {
      forall position: int | 0 <= position < this.pending.count
        ensures this.pending.entries[position] in this.CoreFootprint() &&
          this.pending.entries[position].queries in this.CoreFootprint()
      {
        assert this.pending.entries[position] in this.pending.EntryObjects();
        assert this.pending.entries[position].queries in this.pending.QueryArrays();
      }
      forall position: int | 0 <= position < this.processing.count
        ensures this.processing.entries[position] in this.CoreFootprint() &&
          this.processing.entries[position].queries in this.CoreFootprint()
      {
        assert this.processing.entries[position] in this.processing.EntryObjects();
        assert this.processing.entries[position].queries in this.processing.QueryArrays();
      }
    }

    method {:isolate_assertions} RegisterAndResolve(docs: seq<int>, queries: seq<int>, resolvedDoc: int)
      requires this.Valid() && !this.stopped && !this.exhausted && |docs| == |queries|
      modifies this.Footprint()
      ensures this.Valid()
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
    {
      this.RegisterAll(docs, queries);
      this.ResolveWithinCore();
      var removed := this.Resolve(resolvedDoc, 0);
    }

    method {:isolate_assertions} Cancel(docId: int, queryId: int, batchNumber: nat) returns (removed: bool)
      requires this.Valid()
      modifies this.pending, this.pending.entries, this.pending.entries[..this.pending.count]
      modifies set position: int | 0 <= position < this.pending.count && this.pending.entries[position] != null :: this.pending.entries[position].queries
      ensures this.Valid()
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted) && this.failures == old(this.failures)
      ensures this.processing.Snapshot() == old(this.processing.Snapshot())
      ensures removed <==> (batchNumber == old(this.pendingNumber) && old(this.pending.Contains(docId, queryId)))
      ensures batchNumber != old(this.pendingNumber) ==> this.pending.Snapshot() == old(this.pending.Snapshot())
      ensures batchNumber == old(this.pendingNumber) ==> !this.pending.Contains(docId, queryId)
      ensures forall otherDoc: int, otherQuery: int :: otherDoc != docId ==>
        (this.pending.Contains(otherDoc, otherQuery) <==> old(this.pending.Contains(otherDoc, otherQuery)))
      ensures forall otherQuery: int :: otherQuery != queryId ==>
        (this.pending.Contains(docId, otherQuery) <==> old(this.pending.Contains(docId, otherQuery)))
    {
      removed := false;
      if batchNumber == this.pendingNumber {
        removed := this.pending.Cancel(docId, queryId);
        assert this.pending.Valid();
        assert unchanged(this.processing, this.processing.entries);
        forall position | 0 <= position < this.processing.count
          ensures unchanged(old(this.processing.entries[position]), old(this.processing.entries[position].queries))
        {
          assert old(this.processing.entries[position]) in old(this.processing.EntryObjects());
          assert old(this.processing.entries[position].queries) in old(this.processing.QueryArrays());
          assert old(this.processing.entries[position]) !in old(this.pending.EntryObjects());
          assert old(this.processing.entries[position].queries) !in old(this.pending.QueryArrays());
        }
        assert this.processing.Valid();
        assert this.pending.EntryObjects() !! this.processing.EntryObjects();
        assert this.pending.QueryArrays() !! this.processing.QueryArrays();
      }
    }

    method {:timeLimitMultiplier 5} ResolveProcessing(docId: int) returns (removed: bool)
      requires this.Valid()
      modifies this, this.processing, this.processing.entries, this.processing.entries[..this.processing.count]
      modifies set position: int | 0 <= position < this.processing.count && this.processing.entries[position] != null :: this.processing.entries[position].queries
      ensures this.Valid()
      ensures this.processing == old(this.processing)
      ensures this.pending == old(this.pending)
      ensures this.pending.Snapshot() == old(this.pending.Snapshot())
      ensures removed <==> docId in old(this.processing.Snapshot())
      ensures removed ==> docId !in this.processing.Snapshot()
      ensures this.processingNumber == (if this.processing.count == 0 then 0 else old(this.processingNumber))
      ensures this.pendingNumber == old(this.pendingNumber)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted) && this.failures == old(this.failures)
      ensures this.processing.EntryObjects() <= old(this.processing.EntryObjects())
      ensures this.processing.QueryArrays() <= old(this.processing.QueryArrays())
    {
      removed := this.processing.Resolve(docId);
      if this.processing.count == 0 { this.processingNumber := 0; }
      this.pending.SnapshotUnchanged();
    }

    method ResolvePending(docId: int) returns (removed: bool)
      requires this.Valid()
      modifies this.pending, this.pending.entries, this.pending.entries[..this.pending.count]
      modifies set position: int | 0 <= position < this.pending.count && this.pending.entries[position] != null :: this.pending.entries[position].queries
      ensures this.Valid()
      ensures this.pending == old(this.pending)
      ensures this.processing == old(this.processing)
      ensures this.processing.Snapshot() == old(this.processing.Snapshot())
      ensures removed <==> docId in old(this.pending.Snapshot())
      ensures removed ==> docId !in this.pending.Snapshot()
      ensures this.pending.EntryObjects() <= old(this.pending.EntryObjects())
      ensures this.pending.QueryArrays() <= old(this.pending.QueryArrays())
    {
      removed := this.pending.Resolve(docId);
      this.processing.SnapshotUnchanged();
    }

    method {:isolate_assertions} {:timeLimitMultiplier 5} Resolve(docId: int, batchHint: nat) returns (removed: bool)
      requires this.Valid()
      modifies this, this.pending, this.processing, this.pending.entries, this.processing.entries
      modifies this.pending.entries[..this.pending.count], this.processing.entries[..this.processing.count]
      modifies set position: int | 0 <= position < this.pending.count && this.pending.entries[position] != null :: this.pending.entries[position].queries
      modifies set position: int | 0 <= position < this.processing.count && this.processing.entries[position] != null :: this.processing.entries[position].queries
      ensures this.Valid()
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted) && this.failures == old(this.failures)
      ensures removed <==> (docId in old(this.pending.Snapshot()) || docId in old(this.processing.Snapshot()))
      ensures batchHint == 0 && docId in old(this.processing.Snapshot()) ==>
        removed && !(docId in this.processing.Snapshot()) && this.pending.Snapshot() == old(this.pending.Snapshot())
      ensures batchHint == old(this.pendingNumber) && docId in old(this.pending.Snapshot()) ==>
        removed && !(docId in this.pending.Snapshot()) && this.processing.Snapshot() == old(this.processing.Snapshot())
    {
      var processingHasDoc := this.processing.HasDoc(docId);
      var pendingHasDoc := this.pending.HasDoc(docId);
      if pendingHasDoc && (batchHint == this.pendingNumber || !processingHasDoc) {
        removed := this.ResolvePending(docId);
      } else if processingHasDoc {
        removed := this.ResolveProcessing(docId);
      } else {
        removed := false;
      }
    }

    method {:timeLimitMultiplier 5} Begin() returns (started: bool)
      requires this.Valid()
      modifies this
      ensures this.Valid()
      ensures started <==> old(this.processing.count) == 0 && old(this.pending.count) > 0 && !old(this.exhausted)
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
      ensures started ==> this.processing == old(this.pending) && this.processing.Snapshot() == old(this.pending.Snapshot())
      ensures started ==> this.processingNumber == old(this.pendingNumber) && this.pendingNumber == old(this.pendingNumber) + 1
      ensures started ==> this.pending.count == 0 && this.failures == 0
      ensures started ==> fresh(this.pending) && fresh(this.pending.entries)
      ensures !started ==> this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures !started ==> this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures !started ==> this.failures == old(this.failures)
    {
      started := false;
      if this.processing.count != 0 || this.pending.count == 0 || this.exhausted { return; }
      this.processing := this.pending;
      this.processingNumber := this.pendingNumber;
      this.pending := new Batch();
      this.pendingNumber := this.pendingNumber + 1;
      this.failures := 0;
      started := true;
    }

    method LoadFailed()
      modifies this
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped)
      ensures this.failures == (if old(this.processing.count) == 0 then 0 else if old(this.failures) >= 3 then old(this.failures) else old(this.failures) + 1)
      ensures this.exhausted == (old(this.exhausted) || (old(this.processing.count) > 0 && old(this.failures) >= 3))
    {
      if this.processing.count == 0 { this.failures := 0; }
      else if this.failures >= 3 { this.exhausted := true; }
      else { this.failures := this.failures + 1; }
    }

    method RetryFailed() returns (restarted: bool)
      modifies this
      ensures restarted == old(this.exhausted)
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped)
      ensures this.exhausted == false
      ensures this.failures == (if restarted then 0 else old(this.failures))
    {
      restarted := this.exhausted;
      if restarted { this.exhausted, this.failures := false, 0; }
    }

    method {:timeLimitMultiplier 5} Finish()
      requires this.Valid()
      modifies this
      ensures this.Valid()
      ensures this.pending == old(this.pending) && this.pending.Snapshot() == old(this.pending.Snapshot())
      ensures this.pendingNumber == old(this.pendingNumber)
      ensures this.processing.count == 0 && this.processingNumber == 0 && this.failures == 0
      ensures this.stopped == old(this.stopped) && this.exhausted == old(this.exhausted)
      ensures fresh(this.processing) && fresh(this.processing.entries)
    {
      this.processing := new Batch();
      this.processingNumber, this.failures := 0, 0;
    }

    method Stop()
      modifies this
      ensures this.stopped
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.failures == old(this.failures) && this.exhausted == old(this.exhausted)
    { this.stopped := true; }
  }
}