include "DocsTreap.dfy"

module FastDocsTreapSmoke {
  import opened FastDocsTreap

  method VerifyBucketLifecycle(bucket: DocNode)
    requires bucket.SortedIds()
    requires bucket.count == 1 && bucket.ids.Length == 4 && bucket.ids[0] == 3
    requires bucket.owned == {bucket, bucket.ids}
    modifies bucket, bucket.ids
  {
    assert bucket.count == 1 && bucket.ids.Length == 4;
    assert 3 in bucket.ids[..bucket.count];
    bucket.InsertId(1);
    assert bucket.count == 2;
    assert 3 in bucket.ids[..bucket.count];
    bucket.InsertId(2);
    assert bucket.count == 3;
    assert 3 in bucket.ids[..bucket.count];
    bucket.InsertId(3);
    assert bucket.count == 3;
    bucket.InsertId(4);
    assert bucket.count == 4;
    bucket.InsertId(5);
    assert bucket.count == 5 && bucket.ids.Length > 4;
    assert bucket.SortedIds();
    assert 1 in bucket.ids[..bucket.count] && 2 in bucket.ids[..bucket.count];
    assert 3 in bucket.ids[..bucket.count] && 4 in bucket.ids[..bucket.count];
    assert 5 in bucket.ids[..bucket.count];

    bucket.RemoveId(3);
    assert bucket.count == 4 && 3 !in bucket.ids[..bucket.count];
    assert 1 in bucket.ids[..bucket.count] && 2 in bucket.ids[..bucket.count];
    assert 4 in bucket.ids[..bucket.count] && 5 in bucket.ids[..bucket.count];
    bucket.RemoveId(99);
    assert bucket.count == 4 && bucket.SortedIds();
  }

  method {:verify false} Main() {
    var bucket := new DocNode(10, 3, 0);
    VerifyBucketLifecycle(bucket);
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