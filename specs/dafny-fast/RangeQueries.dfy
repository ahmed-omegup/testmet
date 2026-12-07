include "Indexes.dfy"

module FastRangeQueries {
  import opened FastIndexSpec
  import opened FastIndexes

  class QueryInfo {
    var minScore: int
    var maxScore: int
    var limit: nat
    var matches: nat
    constructor(minScore: int, maxScore: int, limit: nat, matches: nat)
      ensures this.minScore == minScore && this.maxScore == maxScore && this.limit == limit
      ensures this.matches == matches
    {
      this.minScore, this.maxScore, this.limit := minScore, maxScore, limit;
      this.matches := matches;
    }
  }

  class RangeQueries {
    const docs: DocIndex
    const queryIndex: QueryIndex
    var queries: array<QueryInfo?>
    var nextId: nat

    constructor(docs: DocIndex, queryIndex: QueryIndex, queryCapacity: nat)
      requires docs.Valid() && docs.Entries() == []
      requires queryIndex.Valid() && queryIndex.Entries() == {}
      requires docs.Repr * queryIndex.Repr == {}
      ensures this.docs.Valid()
      ensures this.docs == docs && this.queryIndex == queryIndex
      ensures this.nextId == 1 && this.queries.Length == queryCapacity + 1
      ensures this.docs.Entries() == [] && this.queryIndex.Valid()
      ensures this.queryIndex.Entries() == {}
      ensures fresh(this.queries) && this !in this.docs.Repr
      ensures this.RegistryValid()
      ensures this.QueryObjects() == {}
      ensures this.IndexesReady()
      ensures forall score: int, id: int, removing: bool :: this.UpdateReady(score, id, removing)
      ensures this.nextId !in EntryIdsOf(this.queryIndex.Entries())
    {
      this.docs := docs;
      this.queryIndex := queryIndex;
      this.queries := new QueryInfo?[queryCapacity + 1](_ => null);
      this.nextId := 1;
      new;
      assert forall i: nat :: i < this.queries.Length ==> this.queries[i] == null;
      assert this.QueryObjects() == {};
    }

    ghost predicate RegistryValid()
      reads this, this.queries
    {
      1 <= this.nextId <= this.queries.Length
    }

    ghost function QueryObjects(): set<QueryInfo>
      reads this, this.queries
    {
      set i: nat | i < this.queries.Length && this.queries[i] != null :: this.queries[i]
    }

    ghost predicate IndexesReady()
      reads this, this.queries, this.docs, this.docs.Repr,
        this.queryIndex, this.queryIndex.Repr
    {
      this.docs.Valid() && this.queryIndex.Valid() &&
      this !in this.docs.Repr && this !in this.queryIndex.Repr &&
      this.queries !in this.docs.Repr && this.queries !in this.queryIndex.Repr &&
      this.docs.Repr * this.queryIndex.Repr == {} &&
      this.QueryObjects() * this.docs.Repr == {} &&
      this.QueryObjects() * this.queryIndex.Repr == {} &&
      (forall i: nat, j: nat ::
        i < j < this.queries.Length && this.queries[i] != null && this.queries[j] != null ==>
          this.queries[i] != this.queries[j]) &&
      (forall entry: IndexEntry :: entry in this.queryIndex.Entries() ==>
        0 <= entry.id < this.queries.Length && this.queries[entry.id] != null)
    }

    ghost predicate UpdateReady(score: int, id: int, removing: bool)
      reads this, this.queries, this.docs, this.docs.Repr,
        this.queryIndex, this.queryIndex.Repr, this.QueryObjects()
    {
      this.docs.Valid() && this.queryIndex.Valid() &&
      this !in this.docs.Repr && this !in this.queryIndex.Repr &&
      this.queries !in this.docs.Repr && this.queries !in this.queryIndex.Repr &&
      this.docs.Repr * this.queryIndex.Repr == {} &&
      this.QueryObjects() * this.docs.Repr == {} &&
      this.QueryObjects() * this.queryIndex.Repr == {} &&
      (forall i: nat, j: nat ::
        i < j < this.queries.Length && this.queries[i] != null && this.queries[j] != null ==>
          this.queries[i] != this.queries[j]) &&
      (forall entry: IndexEntry :: (entry in this.queryIndex.Entries() &&
        EntryMatches(entry, score, EntriesBeforeRank(this.docs.Entries(), score, true, id))) ==>
          0 <= entry.id < this.queries.Length && this.queries[entry.id] != null &&
          (!removing || this.queries[entry.id].matches > 0))
    }

    lemma ReadyToAdd(score: int, id: int)
      requires this.IndexesReady()
      ensures this.UpdateReady(score, id, false)
    {
    }

    method SeedDocument(score: int, id: int)
      requires this.docs.Valid()
      requires this !in this.docs.Repr
      modifies this.docs.Repr
      ensures this.docs.Valid()
      ensures PairsOf(this.docs.Entries()) ==
        PairsOf(old(this.docs.Entries())) + {(score, id)}
      ensures fresh(this.docs.Repr - old(this.docs.Repr))
      ensures this !in this.docs.Repr
    {
      this.docs.Add(score, id);
    }

    method InitialSelection(minScore: int, maxScore: int, limit: nat)
        returns (start: nat, matches: nat)
      requires this.docs.Valid()
      ensures start == EntriesBeforeRank(this.docs.Entries(), minScore, false, 0)
      ensures matches == |TakeIds(RangeIds(this.docs.Entries(), minScore, maxScore), limit)|
      ensures matches <= limit
      ensures minScore > maxScore ==> matches == 0
    {
      start := this.docs.Rank(minScore, false, 0);
      var upper := this.docs.CountAtMost(maxScore);
      var count := if upper > start then upper - start else 0;
      matches := if count < limit then count else limit;
      RangeIdsCount(this.docs.Entries(), minScore, maxScore);
      TakeIdsLength(RangeIds(this.docs.Entries(), minScore, maxScore), limit);
    }

    method ReserveQueryId() returns (id: nat)
      requires this.RegistryValid()
      modifies this
      ensures this.RegistryValid()
      ensures id == old(this.nextId) && this.nextId == id + 1
      ensures this.queries.Length ==
        (if old(this.nextId) == old(this.queries.Length)
         then 2 * old(this.queries.Length) else old(this.queries.Length))
      ensures forall index: nat :: index < old(this.queries.Length) ==>
        this.queries[index] == old(this.queries[index])
      ensures forall index: nat :: old(this.queries.Length) <= index < this.queries.Length ==>
        this.queries[index] == null
      ensures this.queries == old(this.queries) || fresh(this.queries)
    {
      if this.nextId == this.queries.Length {
        var expanded := new QueryInfo?[2 * this.queries.Length](_ => null);
        var index := 0;
        while index < this.queries.Length
          modifies expanded
          invariant 0 <= index <= this.queries.Length
          invariant expanded.Length == 2 * this.queries.Length
          invariant forall i: nat :: i < index ==> expanded[i] == this.queries[i]
          invariant forall i: nat :: index <= i < expanded.Length ==> expanded[i] == null
        {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      id := this.nextId;
      this.nextId := this.nextId + 1;
    }

    method StoreQueryInfo(id: nat, minScore: int, maxScore: int, limit: nat, matches: nat)
      requires id < this.queries.Length
      modifies this.queries
      ensures this.queries[id] != null && fresh(this.queries[id])
      ensures this.queries[id].minScore == minScore && this.queries[id].maxScore == maxScore
      ensures this.queries[id].limit == limit && this.queries[id].matches == matches
      ensures forall index: nat :: index < this.queries.Length && index != id ==>
        this.queries[index] == old(this.queries[index])
    {
      this.queries[id] := new QueryInfo(minScore, maxScore, limit, matches);
    }

    method ClearQueryInfo(id: nat)
      requires id < this.queries.Length
      modifies this.queries
      ensures this.queries[id] == null
      ensures forall index: nat :: index < this.queries.Length && index != id ==>
        this.queries[index] == old(this.queries[index])
    {
      this.queries[id] := null;
    }

    method {:isolate_assertions} AddQuery(minScore: int, maxScore: int, limit: nat) returns (id: nat)
      requires this.RegistryValid() && this.docs.Valid() && this.queryIndex.Valid()
      requires this.nextId !in EntryIdsOf(this.queryIndex.Entries())
      requires this !in this.docs.Repr && this !in this.queryIndex.Repr
      requires this.queries !in this.docs.Repr && this.queries !in this.queryIndex.Repr
      requires this.docs.Repr * this.queryIndex.Repr == {}
      modifies this, this.queries, this.queryIndex.Repr
      ensures this.RegistryValid() && this.docs.Valid() && this.queryIndex.Valid()
      ensures old(this.IndexesReady()) ==> this.IndexesReady()
      ensures id == old(this.nextId)
      ensures id < this.queries.Length && this.queries[id] != null
      ensures forall query: QueryInfo :: query in this.QueryObjects() ==> query in old(this.QueryObjects()) || fresh(query)
      ensures this.queries.Length >= old(this.queries.Length)
      ensures forall index: nat :: index < old(this.queries.Length) && index != id ==>
        this.queries[index] == old(this.queries[index])
      ensures this.queries[id].minScore == minScore && this.queries[id].maxScore == maxScore
      ensures this.queries[id].limit == limit
      ensures this.queries[id].matches == |TakeIds(RangeIds(this.docs.Entries(), minScore, maxScore), limit)|
      ensures this.docs.Entries() == old(this.docs.Entries())
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures this.queryIndex.Entries() == old(this.queryIndex.Entries()) +
        {IndexEntry(id, minScore, maxScore,
          EntriesBeforeRank(this.docs.Entries(), minScore, false, 0) + limit)}
    {
      ghost var docRepr := this.docs.Repr;
      ghost var indexRepr := this.queryIndex.Repr;
      ghost var beforeQueries := this.queries[..];
      ghost var beforeObjects := this.QueryObjects();
      ghost var wasReady := this.IndexesReady();
      assert wasReady ==> beforeObjects * docRepr == {} && beforeObjects * indexRepr == {};
      forall obj: object | obj in docRepr
        ensures obj !in this.queryIndex.Repr && obj != this && obj != this.queries
      {
        if obj in this.queryIndex.Repr {
          assert obj in docRepr * this.queryIndex.Repr;
          assert false;
        }
      }
      id := this.ReserveQueryId();
      var start, matches := this.InitialSelection(minScore, maxScore, limit);
      var effective := start + limit;
      label BeforeInsert:
      this.queryIndex.Add(minScore, id, effective, maxScore);
      assert unchanged@BeforeInsert(docRepr);
      assert this.queries !in this.queryIndex.Repr;
      this.StoreQueryInfo(id, minScore, maxScore, limit, matches);
      if wasReady {
        forall i: nat | i < this.queries.Length && this.queries[i] != null
          ensures this.queries[i] in beforeObjects || fresh(this.queries[i])
        {
          if i != id {
            assert i < |beforeQueries|;
            assert this.queries[i] == beforeQueries[i];
            assert beforeQueries[i] in beforeObjects;
          }
        }
        forall query: QueryInfo | query in this.QueryObjects()
          ensures query !in this.docs.Repr && query !in this.queryIndex.Repr
        {
          var i: nat :| i < this.queries.Length && this.queries[i] == query;
          if query in beforeObjects {
            if query in docRepr {
              assert query in beforeObjects * docRepr;
              assert false;
            }
            if query in indexRepr {
              assert query in beforeObjects * indexRepr;
              assert false;
            }
          }
        }
        forall i: nat, j: nat | i < j < this.queries.Length &&
          this.queries[i] != null && this.queries[j] != null
          ensures this.queries[i] != this.queries[j]
        {
          if i != id && j != id {
            assert i < |beforeQueries| && j < |beforeQueries|;
            assert this.queries[i] == beforeQueries[i] && this.queries[j] == beforeQueries[j];
          }
        }
      }
    }

    method {:isolate_assertions} RemoveQuery(id: nat)
      requires this.queryIndex.Valid()
      requires this !in this.queryIndex.Repr && this.queries !in this.queryIndex.Repr
      modifies this.queries, this.queryIndex.Repr
      ensures this.queryIndex.Valid()
      ensures id >= this.queries.Length || old(this.queries[id]) == null ==>
        this.queryIndex.Entries() == old(this.queryIndex.Entries())
      ensures id < this.queries.Length && old(this.queries[id]) != null ==>
        this.queries[id] == null &&
        this.queryIndex.Entries() ==
          old(set entry: IndexEntry | entry in this.queryIndex.Entries() &&
            !(entry.id == id && entry.key == this.queries[id].minScore))
      ensures forall index: nat :: index < this.queries.Length && index != id ==>
        this.queries[index] == old(this.queries[index])
    {
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      this.queryIndex.Remove(query.minScore, id);
      this.ClearQueryInfo(id);
    }

    method Covering(score: int, id: int) returns (queries: seq<int>)
      requires this.docs.Valid() && this.queryIndex.Valid()
      requires this !in this.queryIndex.Repr
      requires this.docs.Repr * this.queryIndex.Repr == {}
      modifies this.queryIndex.Repr
      ensures this.docs.Valid() && this.queryIndex.Valid()
      ensures old(this.IndexesReady()) ==> this.IndexesReady()
      ensures this.docs.Repr == old(this.docs.Repr)
      ensures this.docs.Entries() == old(this.docs.Entries())
      ensures this.queryIndex.Entries() == old(this.queryIndex.Entries())
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures forall queryId: int :: queryId in queries <==>
        exists entry: IndexEntry :: entry in this.queryIndex.Entries() && entry.id == queryId &&
          EntryMatches(entry, score, EntriesBeforeRank(this.docs.Entries(), score, true, id))
      ensures forall i: nat, j: nat :: i < j < |queries| ==> queries[i] != queries[j]
    {
      var rank := this.docs.Rank(score, true, id);
      assert this.docs in this.docs.Repr;
      assert this.docs.Repr * this.queryIndex.Repr == {};
      if this.docs in this.queryIndex.Repr {
        assert this.docs in this.docs.Repr * this.queryIndex.Repr;
        assert false;
      }
      ghost var docRepr := this.docs.Repr;
      forall obj: object | obj in docRepr
        ensures obj !in this.queryIndex.Repr
      {
        if obj in this.queryIndex.Repr {
          assert obj in docRepr * this.queryIndex.Repr;
          assert false;
        }
      }
      label BeforeCollect:
      queries := this.queryIndex.CollectForValue(score, rank);
      assert unchanged@BeforeCollect(this.docs, docRepr);
    }

    method {:isolate_assertions} DecrementMatched(matched: seq<int>)
      requires forall i: nat :: i < |matched| ==>
        0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null &&
        this.queries[matched[i]].matches > 0
      requires forall i: nat, j: nat :: i < j < |matched| ==>
        this.queries[matched[i]] != this.queries[matched[j]]
      modifies set i: nat | i < |matched| :: this.queries[matched[i]]
      ensures forall i: nat :: i < |matched| ==>
        this.queries[matched[i]].matches == old(this.queries[matched[i]].matches) - 1
    {
      var index := 0;
      while index < |matched|
        invariant 0 <= index <= |matched|
        invariant forall i: nat :: i < |matched| ==>
          0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null
        invariant forall i: nat, j: nat :: i < j < |matched| ==>
          this.queries[matched[i]] != this.queries[matched[j]]
        invariant forall i: nat :: i < |matched| ==>
          this.queries[matched[i]].matches ==
            old(this.queries[matched[i]].matches) - (if i < index then 1 else 0)
      {
        var query := this.queries[matched[index]];
        query.matches := query.matches - 1;
        index := index + 1;
      }
    }

    method {:isolate_assertions} CoveringReady(score: int, id: int, removing: bool)
        returns (matched: seq<int>)
      requires this.UpdateReady(score, id, removing)
      modifies this.queryIndex.Repr
      ensures this.UpdateReady(score, id, removing)
      ensures this.docs.Repr == old(this.docs.Repr)
      ensures this.QueryObjects() == old(this.QueryObjects())
      ensures this.docs.Entries() == old(this.docs.Entries())
      ensures this.queryIndex.Entries() == old(this.queryIndex.Entries())
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures forall queryId: int :: queryId in matched <==>
        exists entry: IndexEntry :: entry in this.queryIndex.Entries() && entry.id == queryId &&
          EntryMatches(entry, score, EntriesBeforeRank(this.docs.Entries(), score, true, id))
      ensures forall i: nat :: i < |matched| ==>
        0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null &&
        (!removing || this.queries[matched[i]].matches > 0)
      ensures forall i: nat, j: nat :: i < j < |matched| ==>
        this.queries[matched[i]] != this.queries[matched[j]]
    {
      ghost var queryFrame := this.QueryObjects();
      forall obj: object | obj in queryFrame
        ensures obj !in this.queryIndex.Repr
      {
        if obj in this.queryIndex.Repr {
          assert obj in queryFrame * this.queryIndex.Repr;
          assert false;
        }
      }
      label BeforeCover:
      matched := this.Covering(score, id);
      assert unchanged@BeforeCover(this.queries, queryFrame);
      forall i: nat | i < |matched|
        ensures 0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null &&
          (!removing || this.queries[matched[i]].matches > 0)
      {
        assert matched[i] in matched;
        assert exists entry: IndexEntry :: (entry in this.queryIndex.Entries() &&
          entry.id == matched[i] &&
          EntryMatches(entry, score, EntriesBeforeRank(this.docs.Entries(), score, true, id)));
        var entry: IndexEntry :| entry in this.queryIndex.Entries() && entry.id == matched[i] &&
          EntryMatches(entry, score, EntriesBeforeRank(this.docs.Entries(), score, true, id));
        assert entry in old@BeforeCover(this.queryIndex.Entries());
        assert EntryMatches(entry, score,
          EntriesBeforeRank(old@BeforeCover(this.docs.Entries()), score, true, id));
        assert old@BeforeCover(this.UpdateReady(score, id, removing));
        assert 0 <= entry.id < this.queries.Length;
        assert this.queries[entry.id] != null;
        assert this.queries[entry.id] in queryFrame;
        assert !removing || this.queries[entry.id].matches > 0;
      }
      forall i: nat, j: nat | i < j < |matched|
        ensures this.queries[matched[i]] != this.queries[matched[j]]
      {
        if matched[i] < matched[j] {
          assert this.queries[matched[i]] != this.queries[matched[j]];
        } else {
          assert matched[j] < matched[i];
          assert this.queries[matched[j]] != this.queries[matched[i]];
        }
      }
    }

    method {:isolate_assertions} RemoveDocument(score: int, id: int) returns (matched: seq<int>)
      requires this.UpdateReady(score, id, true)
      requires (score, id) in PairsOf(this.docs.Entries())
      modifies this.docs.Repr, this.queryIndex.Repr, this.QueryObjects()
      ensures this.docs.Valid() && this.queryIndex.Valid()
      ensures old(this.IndexesReady()) ==> this.IndexesReady()
      ensures this.docs.Repr <= old(this.docs.Repr)
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures PairsOf(this.docs.Entries()) == PairsOf(old(this.docs.Entries())) - {(score, id)}
      ensures this.queryIndex.Entries() ==
        old(set entry: IndexEntry | entry in this.queryIndex.Entries() :: ShiftEntry(entry, score, -1))
      ensures forall queryId: int :: queryId in matched <==>
        exists entry: IndexEntry :: entry in old(this.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, score, EntriesBeforeRank(old(this.docs.Entries()), score, true, id))
      ensures forall i: nat :: i < |matched| ==>
        0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null
      ensures forall i: nat :: i < |matched| ==>
        this.queries[matched[i]].matches == old(this.queries[matched[i]].matches) - 1
    {
      ghost var docFrame := this.docs.Repr;
      ghost var indexFrame := this.queryIndex.Repr;
      ghost var queryFrame := this.QueryObjects();
      forall obj: object | obj in docFrame
        ensures obj !in indexFrame && obj !in queryFrame
      {
        if obj in indexFrame {
          assert obj in docFrame * indexFrame;
          assert false;
        }
        if obj in queryFrame {
          assert obj in queryFrame * docFrame;
          assert false;
        }
      }
      forall obj: object | obj in queryFrame
        ensures obj !in indexFrame
      {
        if obj in indexFrame {
          assert obj in queryFrame * indexFrame;
          assert false;
        }
      }
      label BeforeCover:
      matched := this.CoveringReady(score, id, true);
      assert unchanged@BeforeCover(this.queries, queryFrame);
      assert this.docs.Repr == docFrame;
      assert this.queryIndex.Repr <= indexFrame + (this.queryIndex.Repr - indexFrame);
      assert fresh(this.queryIndex.Repr - indexFrame);
      this.docs.Remove(score, id);
      this.queryIndex.RangeAddKeysGreaterThan(score, -1);
      this.DecrementMatched(matched);
    }

    method {:isolate_assertions} IncrementMatched(matched: seq<int>) returns (blocked: seq<int>)
      requires forall i: nat :: i < |matched| ==>
        0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null
      requires forall i: nat, j: nat :: i < j < |matched| ==>
        this.queries[matched[i]] != this.queries[matched[j]]
      modifies set i: nat | i < |matched| :: this.queries[matched[i]]
      ensures forall i: nat :: i < |matched| ==>
        this.queries[matched[i]].matches == old(this.queries[matched[i]].matches) +
          (if old(this.queries[matched[i]].matches) < this.queries[matched[i]].limit then 1 else 0)
      ensures forall id: int :: id in blocked <==>
        exists i: nat :: i < |matched| && matched[i] == id &&
          old(this.queries[matched[i]].matches) >= this.queries[matched[i]].limit
      ensures |blocked| <= |matched|
    {
      var blockedIds := new int[|matched|];
      var blockedCount := 0;
      var index := 0;
      while index < |matched|
        invariant 0 <= index <= |matched| && 0 <= blockedCount <= index
        invariant forall i: nat :: i < |matched| ==>
          0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null
        invariant forall i: nat, j: nat :: i < j < |matched| ==>
          this.queries[matched[i]] != this.queries[matched[j]]
        invariant forall i: nat :: i < |matched| ==>
          this.queries[matched[i]].matches == old(this.queries[matched[i]].matches) +
            (if i < index && old(this.queries[matched[i]].matches) < this.queries[matched[i]].limit
             then 1 else 0)
        invariant forall id: int :: id in blockedIds[..blockedCount] <==>
          exists i: nat :: i < index && matched[i] == id &&
            old(this.queries[matched[i]].matches) >= this.queries[matched[i]].limit
      {
        var query := this.queries[matched[index]];
        ghost var beforeBlocked := blockedIds[..blockedCount];
        if query.matches < query.limit {
          query.matches := query.matches + 1;
          assert blockedIds[..blockedCount] == beforeBlocked;
        } else {
          blockedIds[blockedCount] := matched[index];
          blockedCount := blockedCount + 1;
          assert blockedIds[..blockedCount] == beforeBlocked + [matched[index]];
        }
        index := index + 1;
      }
      blocked := blockedIds[..blockedCount];
    }

    method {:isolate_assertions} AddDocument(score: int, id: int) returns (matched: seq<int>, blocked: seq<int>)
      requires this.UpdateReady(score, id, false)
      requires (score, id) !in PairsOf(this.docs.Entries())
      modifies this.docs.Repr, this.queryIndex.Repr, this.QueryObjects()
      ensures this.docs.Valid() && this.queryIndex.Valid()
      ensures old(this.IndexesReady()) ==> this.IndexesReady()
      ensures fresh(this.docs.Repr - old(this.docs.Repr))
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures PairsOf(this.docs.Entries()) == PairsOf(old(this.docs.Entries())) + {(score, id)}
      ensures this.queryIndex.Entries() ==
        old(set entry: IndexEntry | entry in this.queryIndex.Entries() :: ShiftEntry(entry, score, 1))
      ensures forall queryId: int :: queryId in matched <==>
        exists entry: IndexEntry :: entry in old(this.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, score, EntriesBeforeRank(old(this.docs.Entries()), score, true, id))
      ensures forall i: nat :: i < |matched| ==>
        0 <= matched[i] < this.queries.Length && this.queries[matched[i]] != null
      ensures forall i: nat :: i < |matched| ==>
        this.queries[matched[i]].matches == old(this.queries[matched[i]].matches) +
          (if old(this.queries[matched[i]].matches) < this.queries[matched[i]].limit then 1 else 0)
      ensures forall queryId: int :: queryId in blocked <==>
        exists i: nat :: i < |matched| && matched[i] == queryId &&
          old(this.queries[matched[i]].matches) >= this.queries[matched[i]].limit
    {
      ghost var docFrame := this.docs.Repr;
      ghost var indexFrame := this.queryIndex.Repr;
      ghost var queryFrame := this.QueryObjects();
      forall obj: object | obj in docFrame
        ensures obj !in indexFrame && obj !in queryFrame
      {
        if obj in indexFrame {
          assert obj in docFrame * indexFrame;
          assert false;
        }
        if obj in queryFrame {
          assert obj in queryFrame * docFrame;
          assert false;
        }
      }
      forall obj: object | obj in queryFrame
        ensures obj !in indexFrame
      {
        if obj in indexFrame {
          assert obj in queryFrame * indexFrame;
          assert false;
        }
      }
      label BeforeCover:
      matched := this.CoveringReady(score, id, false);
      assert unchanged@BeforeCover(this.queries, queryFrame);
      assert this.docs.Repr == docFrame;
      assert fresh(this.queryIndex.Repr - indexFrame);
      this.docs.Add(score, id);
      this.queryIndex.RangeAddKeysGreaterThan(score, 1);
      blocked := this.IncrementMatched(matched);
    }

    method GetDocs(id: nat) returns (docs: seq<int>)
      requires this.docs.Valid()
      ensures id >= this.queries.Length || this.queries[id] == null ==> docs == []
      ensures id < this.queries.Length && this.queries[id] != null ==>
        docs == TakeIds(RangeIds(this.docs.Entries(),
          this.queries[id].minScore, this.queries[id].maxScore), this.queries[id].limit)
      ensures id < this.queries.Length && this.queries[id] != null ==>
        |docs| <= this.queries[id].limit
    {
      if id >= this.queries.Length || this.queries[id] == null { docs := []; return; }
      var query := this.queries[id];
      docs := this.docs.CollectRange(query.minScore, query.maxScore, query.limit);
    }

    method DocForQueryAt(query: QueryInfo, offset: nat) returns (found: bool, docId: int)
      requires this.docs.Valid()
      ensures found <==>
        EntriesBeforeRank(this.docs.Entries(), query.minScore, false, 0) + offset <
          |this.docs.Entries()| &&
        this.docs.Entries()[EntriesBeforeRank(this.docs.Entries(), query.minScore, false, 0) + offset].0 <=
          query.maxScore
      ensures found ==> (docId ==
        this.docs.Entries()[EntriesBeforeRank(this.docs.Entries(), query.minScore, false, 0) + offset].1)
      ensures !found ==> docId == 0
    {
      var start := this.docs.Rank(query.minScore, false, 0);
      var hasDocument, score, id := this.docs.GetAtRank(start + offset);
      found := hasDocument && score <= query.maxScore;
      docId := if found then id else 0;
    }

    method {:isolate_assertions} ChangeDocuments(id: int, hasOld: bool, oldScore: int,
        hasNew: bool, newScore: int)
        returns (oldMatches: seq<int>, newMatches: seq<int>, blocked: seq<int>)
      requires this.IndexesReady()
      requires !(hasOld && hasNew && oldScore == newScore)
      requires hasOld ==> (this.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.docs.Entries()))
      requires hasNew ==> (newScore, id) !in PairsOf(this.docs.Entries())
      modifies this.docs.Repr, this.queryIndex.Repr, this.QueryObjects()
      ensures this.IndexesReady()
      ensures this.QueryObjects() == old(this.QueryObjects())
      ensures fresh(this.docs.Repr - old(this.docs.Repr))
      ensures fresh(this.queryIndex.Repr - old(this.queryIndex.Repr))
      ensures PairsOf(this.docs.Entries()) ==
        (PairsOf(old(this.docs.Entries())) - (if hasOld then {(oldScore, id)} else {})) +
          (if hasNew then {(newScore, id)} else {})
      ensures !hasOld ==> oldMatches == []
      ensures !hasNew ==> newMatches == []
      ensures forall queryId: int :: queryId in oldMatches <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in newMatches <==>
        exists entry: IndexEntry :: entry in old(this.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.docs.Entries()), newScore, true, id)))
      ensures hasOld && hasNew ==> (forall queryId: int :: queryId in newMatches <==>
        exists entry: IndexEntry :: entry in old(this.queryIndex.Entries()) &&
          entry.id == queryId && EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
            EntriesBeforeRank(old(this.docs.Entries()), newScore, true, id) -
              (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0)))
    {
      ghost var beforeDocs := this.docs.Entries();
      ghost var beforeIndex := this.queryIndex.Entries();
      oldMatches, newMatches, blocked := [], [], [];
      if !hasOld {
        if hasNew {
          this.ReadyToAdd(newScore, id);
          newMatches, blocked := this.AddDocument(newScore, id);
        }
        return;
      }
      oldMatches := this.RemoveDocument(oldScore, id);
      assert forall queryId: int :: queryId in oldMatches <==>
        exists entry: IndexEntry :: (entry in beforeIndex && entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(beforeDocs, oldScore, true, id)));
      if !hasNew { return; }
      this.ReadyToAdd(newScore, id);
      ghost var removedIndexFrame := this.queryIndex.Repr;
      ghost var preAddIndex := this.queryIndex.Entries();
      ghost var preAddRank := EntriesBeforeRank(this.docs.Entries(), newScore, true, id);
      EntriesBeforeRankAfterRemove(beforeDocs, this.docs.Entries(),
        (oldScore, id), newScore, true, id);
      ghost var cutoff := EntriesBeforeRank(beforeDocs, newScore, true, id) -
        (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0);
      assert preAddRank == cutoff;
      newMatches, blocked := this.AddDocument(newScore, id);
      assert fresh(this.queryIndex.Repr - old(this.queryIndex.Repr)) by {
        assert this.queryIndex.Repr - old(this.queryIndex.Repr) <=
          (this.queryIndex.Repr - removedIndexFrame) +
            (removedIndexFrame - old(this.queryIndex.Repr));
      }
      ShiftedMatches(beforeIndex, preAddIndex, oldScore, -1, newScore, cutoff, newMatches);
    }

    method FillGap(id: nat) returns (found: bool, docId: int)
      requires this.docs.Valid()
      requires id < this.queries.Length && this.queries[id] != null ==>
        this.queries[id] !in this.docs.Repr
      modifies if id < this.queries.Length && this.queries[id] != null then {this.queries[id]} else {}
      ensures this.docs.Valid()
      ensures old(this.IndexesReady()) ==> this.IndexesReady()
      ensures (id >= this.queries.Length || this.queries[id] == null ||
        old(this.queries[id].matches) >= this.queries[id].limit) ==> !found && docId == 0
      ensures id < this.queries.Length && this.queries[id] != null ==>
        this.queries[id].matches == old(this.queries[id].matches) + (if found then 1 else 0)
      ensures found ==> (id < this.queries.Length && this.queries[id] != null &&
        var index := EntriesBeforeRank(this.docs.Entries(),
          this.queries[id].minScore, false, 0) + old(this.queries[id].matches);
        index < |this.docs.Entries()| &&
        this.docs.Entries()[index].0 <= this.queries[id].maxScore &&
        docId == this.docs.Entries()[index].1)
    {
      found, docId := false, 0;
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      if query.matches >= query.limit { return; }
      if old(this.IndexesReady()) {
        assert query in this.QueryObjects();
        if query in this.queryIndex.Repr {
          assert query in this.QueryObjects() * this.queryIndex.Repr;
          assert false;
        }
      }
      found, docId := this.DocForQueryAt(query, query.matches);
      if found { query.matches := query.matches + 1; }
    }

    method PickOverflowDoc(id: nat) returns (found: bool, docId: int)
      requires this.docs.Valid()
      ensures (id >= this.queries.Length || this.queries[id] == null ||
        this.queries[id].matches < this.queries[id].limit) ==> !found && docId == 0
      ensures found ==> (id < this.queries.Length && this.queries[id] != null &&
        this.queries[id].matches >= this.queries[id].limit &&
        var index := EntriesBeforeRank(this.docs.Entries(),
          this.queries[id].minScore, false, 0) + this.queries[id].limit;
        index < |this.docs.Entries()| &&
        this.docs.Entries()[index].0 <= this.queries[id].maxScore &&
        docId == this.docs.Entries()[index].1)
    {
      found, docId := false, 0;
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      if query.matches < query.limit { return; }
      found, docId := this.DocForQueryAt(query, query.limit);
    }
  }
}