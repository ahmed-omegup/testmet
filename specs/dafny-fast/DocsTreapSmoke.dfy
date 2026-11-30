include "DocsTreap.dfy"

module FastDocsTreapSmoke {
  import opened FastDocsTreap

  method {:verify false} Main() {
    var tree := new DocsTreap();
    tree.Add(20, 7);
    tree.Add(10, 4);
    tree.Add(10, 2);
    tree.Add(30, 8);
    tree.Add(10, 4);
    tree.Add(10, 1);
    tree.Add(10, 3);
    tree.Add(10, 5);
    var ids := tree.CollectRange(10, 20, 3);
    expect ids == [1, 2, 3];
    var count := tree.CountAtMost(10);
    expect count == 5;
    tree.Remove(10, 1);
    tree.Remove(10, 3);
    tree.Remove(10, 5);
    var rank := tree.Rank(10, true, 4);
    expect rank == 1;
    var found, score, id := tree.GetAtRank(1);
    expect found && score == 10 && id == 4;
    tree.Remove(10, 2);
    tree.Remove(30, 8);
    tree.Remove(10, 99);
    rank := tree.Rank(20, false, 0);
    expect rank == 1;
    found, score, id := tree.GetAtRank(1);
    expect found && score == 20 && id == 7;
    found, score, id := tree.GetAtRank(2);
    expect !found;
    print "docs treap smoke passed\n";
  }
}