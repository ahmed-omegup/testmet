include "QueryIndex.dfy"

module FastQueryIndexSmoke {
  import opened FastIndexes
  import opened FastQueryIndex

  method {:isolate_assertions} Main() {
    var index: QueryIndex := new QueryTreapIndex(0);
    index.Add(10, 1, 3, 30);
    index.Add(10, 2, 8, 15);
    index.Add(20, 3, 5, 40);
    var matches := index.CollectForValue(12, 4);
    expect 2 in matches && 1 !in matches && 3 !in matches;
    index.RangeAddKeysGreaterThan(10, 4);
    matches := index.CollectForValue(25, 8);
    expect 3 in matches && 1 !in matches && 2 !in matches;
    index.Remove(10, 2);
    matches := index.CollectForValue(12, 4);
    expect 2 !in matches && |matches| == 0;
    index.Remove(99, 1);
    matches := index.CollectForValue(25, 8);
    expect 3 in matches;
    print "query index smoke passed\n";
  }
}
