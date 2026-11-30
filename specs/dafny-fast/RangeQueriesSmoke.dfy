include "RangeQueries.dfy"

module FastRangeQueriesSmoke {
  import opened FastRangeQueries

  method {:verify false} Main() {
    var engine := new RangeQueries(8);
    engine.SeedDocument(10, 1);
    engine.SeedDocument(20, 2);
    engine.SeedDocument(30, 3);
    var queryId := engine.AddQuery(0, 100, 2);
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