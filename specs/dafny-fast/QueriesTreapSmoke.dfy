include "QueriesTreap.dfy"

module FastQueriesTreapSmoke {
  import opened FastQueriesTreap

  method {:verify false} Main() {
    var tree := new QueriesTreap(8);
    tree.Add(10, 1, 5, 20);
    tree.Add(20, 2, 8, 30);
    tree.Add(10, 3, 9, 15);
    var ids := tree.CollectForValue(12, 4);
    expect multiset(ids) == multiset{1, 3};
    tree.RangeAddKeysGreaterThan(10, -5);
    var accumulated := tree.AccumulatedAddAtKey(20);
    expect accumulated == -5;
    ids := tree.CollectForValue(25, 4);
    expect |ids| == 0;
    tree.RangeAddKeysGreaterThan(10, 3);
    accumulated := tree.AccumulatedAddAtKey(20);
    expect accumulated == -2;
    ids := tree.CollectForValue(25, 4);
    expect ids == [2];
    tree.Remove(10, 1);
    ids := tree.CollectForValue(12, 4);
    expect ids == [3];
    var growing := new QueriesTreap(0);
    var index := 0;
    while index < 20 {
      growing.Add(1, index, 10, 20);
      index := index + 1;
    }
    ids := growing.CollectForValue(2, 0);
    expect |ids| == 20;
    index := 0;
    while index < 20 {
      expect ids[index] == index;
      index := index + 1;
    }
    print "queries treap smoke passed\n";
  }
}