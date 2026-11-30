include "DocsTreap.dfy"
include "QueriesTreap.dfy"

module FastRangeQueries {
  import opened FastDocsTreap
  import opened FastQueriesTreap

  class QueryInfo {
    var minScore: int
    var maxScore: int
    var limit: nat
    var matches: nat
    var baseScore: int

    constructor(minScore: int, maxScore: int, limit: nat, matches: nat, baseScore: int) {
      this.minScore, this.maxScore, this.limit := minScore, maxScore, limit;
      this.matches, this.baseScore := matches, baseScore;
    }
  }

  class RangeQueries {
    var docs: DocsTreap
    var queryIndex: QueriesTreap
    var queries: array<QueryInfo?>
    var nextId: nat

    constructor(queryCapacity: nat) {
      this.docs := new DocsTreap();
      this.queryIndex := new QueriesTreap(queryCapacity);
      this.queries := new QueryInfo?[queryCapacity + 1];
      this.nextId := 1;
    }

    method {:verify false} SeedDocument(score: int, id: int) {
      this.docs.Add(score, id);
    }

    method {:verify false} AddQuery(minScore: int, maxScore: int, limit: nat) returns (id: nat) {
      if this.nextId == this.queries.Length {
        var expanded := new QueryInfo?[2 * this.queries.Length];
        var index := 0;
        while index < this.queries.Length {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      id := this.nextId;
      this.nextId := this.nextId + 1;
      var start := this.docs.Rank(minScore, false, 0);
      var upper := this.docs.CountAtMost(maxScore);
      var count := if upper > start then upper - start else 0;
      var matches := if count < limit then count else limit;
      var effective := start + limit;
      this.queryIndex.Add(minScore, id, effective, maxScore);
      var accumulated := this.queryIndex.AccumulatedAddAtKey(minScore);
      this.queries[id] := new QueryInfo(minScore, maxScore, limit, matches, effective - accumulated);
    }

    method {:verify false} RemoveQuery(id: nat) {
      if id >= this.queries.Length || this.queries[id] == null { return; }
      var query := this.queries[id];
      this.queryIndex.Remove(query.minScore, id);
      this.queries[id] := null;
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

    method {:verify false} GetDocs(id: nat) returns (docs: seq<int>) {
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