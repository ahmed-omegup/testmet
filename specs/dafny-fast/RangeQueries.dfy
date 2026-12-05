include "treaps/DocsTreap.dfy"
include "treaps/QueriesTreap.dfy"

module FastRangeQueries {
  import opened FastDocsTreap
  import opened FastQueryNodes
  import opened FastQueryShapes
  import opened FastQueriesTreap

  lemma RangeIdsCount(entries: seq<(int, int)>, minScore: int, maxScore: int)
    ensures |RangeIds(entries, minScore, maxScore)| ==
      (if EntriesAtMost(entries, maxScore) > EntriesBeforeRank(entries, minScore, false, 0)
       then EntriesAtMost(entries, maxScore) - EntriesBeforeRank(entries, minScore, false, 0)
       else 0)
    ensures minScore <= maxScore ==>
      EntriesBeforeRank(entries, minScore, false, 0) <= EntriesAtMost(entries, maxScore)
    ensures minScore > maxScore ==>
      EntriesAtMost(entries, maxScore) <= EntriesBeforeRank(entries, minScore, false, 0)
    decreases |entries|
  {
    if |entries| > 0 {
      RangeIdsCount(entries[1..], minScore, maxScore);
      reveal RangeIds();
      reveal EntriesAtMost();
      reveal EntriesBeforeRank();
      reveal EntryBeforeRank();
    }
  }

  class QueryInfo {
    var minScore: int
    var maxScore: int
    var limit: nat
    var matches: nat
    var baseScore: int

    constructor(minScore: int, maxScore: int, limit: nat, matches: nat, baseScore: int)
      ensures this.minScore == minScore && this.maxScore == maxScore && this.limit == limit
      ensures this.matches == matches && this.baseScore == baseScore
    {
      this.minScore, this.maxScore, this.limit := minScore, maxScore, limit;
      this.matches, this.baseScore := matches, baseScore;
    }
  }

  class RangeQueries {
    var docs: DocsTreap
    var queryIndex: QueriesTreap
    var queries: array<QueryInfo?>
    var nextId: nat

    constructor(queryCapacity: nat)
      ensures this.docs.Valid()
      ensures this.nextId == 1 && this.queries.Length == queryCapacity + 1
      ensures this.docs.root == null && this.docs.Footprint() == {}
      ensures fresh(this.docs) && fresh(this.queries)
      ensures this.RegistryValid()
    {
      this.docs := new DocsTreap();
      this.queryIndex := new QueriesTreap(queryCapacity);
      this.queries := new QueryInfo?[queryCapacity + 1];
      this.nextId := 1;
    }

    ghost predicate RegistryValid()
      reads this, this.queries
    {
      1 <= this.nextId <= this.queries.Length
    }

    method SeedDocument(score: int, id: int)
      requires this.docs.Valid()
      requires this !in this.docs.Footprint()
      modifies this.docs, this.docs.Footprint()
      ensures this.docs.Valid()
      ensures ViewPairs(ViewOf(this.docs.root)) ==
        old(ViewPairs(ViewOf(this.docs.root))) + {(score, id)}
      ensures fresh(this.docs.Footprint() - old(this.docs.Footprint()))
      ensures this !in this.docs.Footprint()
    {
      this.docs.Add(score, id);
    }

    method InitialSelection(minScore: int, maxScore: int, limit: nat)
        returns (start: nat, matches: nat)
      requires this.docs.Valid()
      ensures start == EntriesBeforeRank(ViewEntries(ViewOf(this.docs.root)), minScore, false, 0)
      ensures matches == |TakeIds(RangeIds(ViewEntries(ViewOf(this.docs.root)), minScore, maxScore), limit)|
      ensures matches <= limit
      ensures minScore > maxScore ==> matches == 0
    {
      start := this.docs.Rank(minScore, false, 0);
      var upper := this.docs.CountAtMost(maxScore);
      var count := if upper > start then upper - start else 0;
      matches := if count < limit then count else limit;
      RangeIdsCount(ViewEntries(ViewOf(this.docs.root)), minScore, maxScore);
      TakeIdsLength(RangeIds(ViewEntries(ViewOf(this.docs.root)), minScore, maxScore), limit);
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
      ensures this.queries == old(this.queries) || fresh(this.queries)
      ensures this.docs == old(this.docs) && this.queryIndex == old(this.queryIndex)
    {
      if this.nextId == this.queries.Length {
        var expanded := new QueryInfo?[2 * this.queries.Length];
        var index := 0;
        while index < this.queries.Length
          modifies expanded
          invariant 0 <= index <= this.queries.Length
          invariant expanded.Length == 2 * this.queries.Length
          invariant forall i: nat :: i < index ==> expanded[i] == this.queries[i]
        {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      id := this.nextId;
      this.nextId := this.nextId + 1;
    }

    method StoreQueryInfo(id: nat, minScore: int, maxScore: int, limit: nat,
        matches: nat, baseScore: int)
      requires id < this.queries.Length
      modifies this.queries
      ensures this.queries[id] != null && fresh(this.queries[id])
      ensures this.queries[id].minScore == minScore && this.queries[id].maxScore == maxScore
      ensures this.queries[id].limit == limit && this.queries[id].matches == matches
      ensures this.queries[id].baseScore == baseScore
      ensures forall index: nat :: index < this.queries.Length && index != id ==>
        this.queries[index] == old(this.queries[index])
    {
      this.queries[id] := new QueryInfo(minScore, maxScore, limit, matches, baseScore);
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

    method {:verify false} AddQuery(minScore: int, maxScore: int, limit: nat) returns (id: nat) {
      id := this.ReserveQueryId();
      var start, matches := this.InitialSelection(minScore, maxScore, limit);
      var effective := start + limit;
      this.queryIndex.Add(minScore, id, effective, maxScore);
      var accumulated := this.queryIndex.AccumulatedAddAtKey(minScore);
      this.StoreQueryInfo(id, minScore, maxScore, limit, matches, effective - accumulated);
    }

    method {:verify false} RemoveQuery(id: nat) {
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      this.queryIndex.Remove(query.minScore, id);
      this.ClearQueryInfo(id);
    }

    method {:verify false} Covering(score: int, id: int) returns (queries: seq<int>) {
      var rank := this.docs.Rank(score, true, id);
      queries := this.queryIndex.CollectForValue(score, rank);
    }

    method {:verify false} RemoveDocument(score: int, id: int) returns (matched: seq<int>) {
      matched := this.Covering(score, id);
      this.docs.Remove(score, id);
      this.queryIndex.RangeAddKeysGreaterThan(score, -1);
      var index := 0;
      while index < |matched| {
        var query := this.queries[matched[index]];
        assert query != null && query.matches > 0;
        query.matches := query.matches - 1;
        index := index + 1;
      }
    }

    method {:verify false} AddDocument(score: int, id: int) returns (matched: seq<int>, blocked: seq<int>) {
      matched := this.Covering(score, id);
      this.docs.Add(score, id);
      this.queryIndex.RangeAddKeysGreaterThan(score, 1);
      var blockedIds := new int[|matched|];
      var blockedCount := 0;
      var index := 0;
      while index < |matched| {
        var query := this.queries[matched[index]];
        assert query != null;
        if query.matches < query.limit {
          query.matches := query.matches + 1;
        } else {
          blockedIds[blockedCount] := matched[index];
          blockedCount := blockedCount + 1;
        }
        index := index + 1;
      }
      blocked := blockedIds[..blockedCount];
    }

    method GetDocs(id: nat) returns (docs: seq<int>)
      requires this.docs.Valid()
      ensures id >= this.queries.Length || this.queries[id] == null ==> docs == []
      ensures id < this.queries.Length && this.queries[id] != null ==>
        docs == TakeIds(RangeIds(ViewEntries(ViewOf(this.docs.root)),
          this.queries[id].minScore, this.queries[id].maxScore), this.queries[id].limit)
      ensures id < this.queries.Length && this.queries[id] != null ==>
        |docs| <= this.queries[id].limit
    {
      if id >= this.queries.Length || this.queries[id] == null { docs := []; return; }
      var query := this.queries[id];
      docs := this.docs.CollectRange(query.minScore, query.maxScore, query.limit);
    }

    method {:verify false} DocForQueryAt(query: QueryInfo, offset: nat) returns (found: bool, docId: int) {
      var start := this.docs.Rank(query.minScore, false, 0);
      var hasDocument, score, id := this.docs.GetAtRank(start + offset);
      found := hasDocument && score <= query.maxScore;
      docId := if found then id else 0;
    }

    method {:verify false} FillGap(id: nat) returns (found: bool, docId: int) {
      found, docId := false, 0;
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      if query.matches >= query.limit { return; }
      found, docId := this.DocForQueryAt(query, query.matches);
      if found { query.matches := query.matches + 1; }
    }

    method {:verify false} PickOverflowDoc(id: nat) returns (found: bool, docId: int) {
      found, docId := false, 0;
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      if query.matches < query.limit { return; }
      found, docId := this.DocForQueryAt(query, query.limit);
    }
  }
}