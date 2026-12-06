include "RangeQueries.dfy"
include "DocsIndex.dfy"
include "QueryIndex.dfy"

module FastRangeQueriesSmoke {
  import opened FastIndexSpec
  import opened FastRangeQueries
  import opened FastIndexes
  import opened FastDocsIndex
  import opened FastQueryIndex

  method NewRanges(capacity: nat) returns (engine: RangeQueries)
    ensures engine.docs.Valid() && engine.docs.Entries() == []
    ensures engine.RegistryValid() && engine.queries.Length == capacity + 1
    ensures engine !in engine.docs.Repr
    ensures engine.queryIndex.Entries() == {} && engine.QueryObjects() == {}
    ensures forall score: int, id: int, removing: bool :: engine.UpdateReady(score, id, removing)
    ensures engine.nextId !in EntryIdsOf(engine.queryIndex.Entries())
    ensures fresh(engine) && fresh(engine.queries) && fresh(engine.docs.Repr)
    ensures fresh(engine.queryIndex.Repr)
  {
    var docs := new DocsTreapIndex();
    var queries := new QueryTreapIndex(capacity);
    engine := new RangeQueries(docs, queries, capacity);
  }

  method {:isolate_assertions} VerifyFirstDocument()
  {
    var engine := NewRanges(0);
    label BeforeAdd:
    var matched, blocked := engine.AddDocument(10, 1);
    assert old@BeforeAdd(engine.queryIndex.Entries()) == {};
    if |matched| > 0 {
      assert matched[0] in matched;
      assert exists entry: IndexEntry :: entry in old@BeforeAdd(engine.queryIndex.Entries()) &&
        entry.id == matched[0] &&
        EntryMatches(entry, 10, EntriesBeforeRank(old@BeforeAdd(engine.docs.Entries()), 10, true, 1));
      assert false;
    }
    if |blocked| > 0 {
      assert blocked[0] in blocked;
      assert exists i: nat :: i < |matched| && matched[i] == blocked[0];
      assert false;
    }
    assert matched == [] && blocked == [];
    assert PairsOf(engine.docs.Entries()) == {(10, 1)};
  }

  method {:isolate_assertions} VerifyReplaceDocument(engine: RangeQueries, id: int, oldScore: int, newScore: int)
    requires engine.IndexesReady() && engine.UpdateReady(oldScore, id, true)
    requires (oldScore, id) in PairsOf(engine.docs.Entries())
    requires (newScore, id) !in PairsOf(engine.docs.Entries())
    modifies engine.docs.Repr, engine.queryIndex.Repr, engine.QueryObjects()
    ensures engine.IndexesReady()
    ensures PairsOf(engine.docs.Entries()) ==
      (PairsOf(old(engine.docs.Entries())) - {(oldScore, id)}) + {(newScore, id)}
  {
    var removed := engine.RemoveDocument(oldScore, id);
    engine.ReadyToAdd(newScore, id);
    var added, blocked := engine.AddDocument(newScore, id);
  }

  method {:isolate_assertions} VerifySelectionComposition(engine: RangeQueries, id: nat)
    requires engine.docs.Valid()
    requires id < engine.queries.Length && engine.queries[id] != null
  {
    var query := engine.queries[id];
    var start, matches := engine.InitialSelection(query.minScore, query.maxScore, query.limit);
    var docs := engine.GetDocs(id);
    assert matches == |docs|;
    assert start == EntriesBeforeRank(engine.docs.Entries(), query.minScore, false, 0);
    assert |docs| <= query.limit;
  }

  method {:isolate_assertions} VerifySeedLifecycle()
  {
    var engine := NewRanges(0);
    engine.SeedDocument(10, 1);
    assert PairsOf(engine.docs.Entries()) == {(10, 1)};
    engine.SeedDocument(10, 1);
    assert PairsOf(engine.docs.Entries()) == {(10, 1)};
    engine.SeedDocument(20, 2);
    assert PairsOf(engine.docs.Entries()) == {(10, 1), (20, 2)};
    var start, matches := engine.InitialSelection(20, 10, 4);
    assert matches == 0;
  }

  method {:isolate_assertions} VerifyRegistryGrowth()
  {
    var engine := NewRanges(0);
    var first := engine.ReserveQueryId();
    assert first == 1 && engine.nextId == 2 && engine.queries.Length == 2;
    engine.StoreQueryInfo(first, 10, 20, 2, 1);
    var firstQuery := engine.queries[first];
    assert firstQuery != null && firstQuery.minScore == 10 && firstQuery.matches == 1;
    var second := engine.ReserveQueryId();
    assert second == 2 && engine.nextId == 3 && engine.queries.Length == 4;
    assert engine.queries[first] == firstQuery;
    engine.StoreQueryInfo(second, 30, 40, 0, 0);
    assert engine.queries[first] == firstQuery;
    assert firstQuery.minScore == 10 && firstQuery.matches == 1;
    assert engine.queries[second] != null && engine.queries[second].limit == 0;
    var third := engine.ReserveQueryId();
    assert third == 3 && engine.nextId == 4 && engine.queries.Length == 4;
    assert engine.queries[first] == firstQuery;
    engine.StoreQueryInfo(third, 50, 60, 1, 0);
    assert engine.queries[first] == firstQuery && engine.queries[second] != null;
    engine.ClearQueryInfo(second);
    assert engine.queries[second] == null && engine.queries[first] == firstQuery;
    assert engine.queries[third] != null;
    engine.ClearQueryInfo(second);
    assert engine.queries[second] == null && engine.queries[first] == firstQuery;
    var fourth := engine.ReserveQueryId();
    assert fourth == 4 && engine.nextId == 5 && engine.queries.Length == 8;
    assert engine.queries[first] == firstQuery && engine.queries[second] == null;
  }

  method {:verify false} Main() {
    var engine := NewRanges(8);
    engine.SeedDocument(10, 1);
    engine.SeedDocument(20, 2);
    engine.SeedDocument(30, 3);
    var start, count := engine.InitialSelection(10, 20, 1);
    expect start == 0 && count == 1;
    start, count := engine.InitialSelection(10, 20, 5);
    expect start == 0 && count == 2;
    start, count := engine.InitialSelection(20, 10, 5);
    expect start == 1 && count == 0;
    start, count := engine.InitialSelection(10, 30, 0);
    expect count == 0;
    var missingDocs := engine.GetDocs(99);
    expect missingDocs == [];
    var queryId := engine.AddQuery(0, 100, 2);
    expect engine.queries[queryId].matches == 2;
    var docs := engine.GetDocs(queryId);
    expect docs == [1, 2];
    var removed := engine.RemoveDocument(10, 1);
    expect removed == [queryId];
    var found, replacement := engine.FillGap(queryId);
    expect found && replacement == 3;
    var matched, blocked := engine.AddDocument(5, 4);
    expect matched == [queryId] && blocked == [queryId];
    var evicted: int;
    found, evicted := engine.PickOverflowDoc(queryId);
    expect found && evicted == 3;
    docs := engine.GetDocs(queryId);
    expect docs == [4, 2];
    engine.RemoveQuery(queryId);
    matched, blocked := engine.AddDocument(1, 5);
    expect matched == [] && blocked == [];
    var index := 0;
    while index < 12 {
      var addedId := engine.AddQuery(0, 100, 1);
      engine.RemoveQuery(addedId);
      index := index + 1;
    }
    print "range queries smoke passed\n";
  }
}