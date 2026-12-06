include "DocsTreap.dfy"

module FastDocsTreapSmoke {
  import opened FastDocsTreap
  import opened FastIndexSpec

  method VerifyBucketLifecycle(bucket: DocNode)
    requires bucket.SortedIds()
    requires bucket.count == 1 && bucket.ids.Length == 4 && bucket.ids[0] == 3
    requires bucket.owned == {bucket, bucket.ids}
    requires bucket.localOwned == {bucket, bucket.ids}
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

  method VerifyRemovalComposition(tree: DocsTreap, node: DocNode?, score: int, id: int) returns (result: DocNode?)
    requires tree.GlobalInvariant(node) && tree.GlobalSorted(node)
    modifies tree.GlobalFootprint(node)
    ensures tree.GlobalInvariant(result) && tree.GlobalSorted(result)
    ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) - {(score, id)}
  {
    var first := tree.RemoveAt(node, score, id);
    assert tree.GlobalInvariant(first) && tree.GlobalSorted(first);
    result := tree.RemoveAt(first, score, id);
    assert tree.GlobalInvariant(result) && tree.GlobalSorted(result);
  }

  method VerifyInsertPairs(tree: DocsTreap, node: DocNode?, score: int, id: int, priority: int) returns (result: DocNode)
    requires tree.TreeShape(node, Unbounded, Unbounded)
    requires tree.TreeHeap(node, Unbounded, Unbounded)
    modifies tree.TreeFootprint(node, Unbounded, Unbounded)
    ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)}
    ensures (score, id) in ViewPairs(ViewOf(result))
  {
    result := tree.InsertAt(node, score, id, priority, Unbounded, Unbounded);
  }

  method {:isolate_assertions} VerifyPublicLifecycle()
  {
    var tree := new DocsTreap();
    tree.Add(10, 1);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1)};
    tree.Add(10, 2);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1), (10, 2)};
    tree.Add(10, 1);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1), (10, 2)};
    tree.Remove(10, 99);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1), (10, 2)};
    tree.Remove(10, 1);
    tree.Remove(10, 2);
    assert ViewPairs(ViewOf(tree.root)) == {};
    tree.Add(10, 1);
    tree.Remove(10, 1);
    assert tree.Valid() && ViewPairs(ViewOf(tree.root)) == {};
  }

  method {:isolate_assertions} VerifyPublicMixedScores()
  {
    var tree := new DocsTreap();
    tree.Add(10, 1);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1)};
    tree.Add(5, 2);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1), (5, 2)};
    tree.Add(20, 3);
    assert ViewPairs(ViewOf(tree.root)) == {(10, 1), (5, 2), (20, 3)};
    tree.Remove(10, 1);
    assert tree.Valid() && ViewPairs(ViewOf(tree.root)) == {(5, 2), (20, 3)};
  }

  lemma FiveEntryRange(minScore: int, maxScore: int)
    ensures RangeIds([(5, 7), (10, 1), (10, 3), (20, 4), (30, 8)], minScore, maxScore) ==
      (if minScore <= 5 <= maxScore then [7] else []) +
      (if minScore <= 10 <= maxScore then [1, 3] else []) +
      (if minScore <= 20 <= maxScore then [4] else []) +
      (if minScore <= 30 <= maxScore then [8] else [])
  {
    RangeIdsAppend([(5, 7), (10, 1)], [(10, 3), (20, 4), (30, 8)], minScore, maxScore);
    RangeIdsAppend([(10, 3), (20, 4)], [(30, 8)], minScore, maxScore);
  }

  method {:isolate_assertions} VerifyRangeResults(tree: DocsTreap)
    requires tree.Valid()
    requires ViewEntries(ViewOf(tree.root)) == [(5, 7), (10, 1), (10, 3), (20, 4), (30, 8)]
  {
    FiveEntryRange(10, 20);
    FiveEntryRange(10, 10);
    FiveEntryRange(5, 30);
    FiveEntryRange(21, 29);
    FiveEntryRange(20, 10);
    assert RangeIds([(5, 7), (10, 1), (10, 3), (20, 4), (30, 8)], 10, 20) == [1, 3, 4];
    TakeIdsPrefix([1, 3, 4], 2);
    TakeIdsPrefix([1, 3, 4], 10);
    var ids := tree.CollectRange(10, 20, 2);
    assert ids == [1, 3];
    ids := tree.CollectRange(10, 20, 10);
    assert ids == [1, 3, 4];
    ids := tree.CollectRange(10, 10, 1);
    assert ids == [1];
    ids := tree.CollectRange(5, 30, 0);
    assert ids == [];
    ids := tree.CollectRange(21, 29, 10);
    assert ids == [];
    ids := tree.CollectRange(20, 10, 10);
    assert ids == [];
  }

  method VerifyEmptyRange()
  {
    var tree := new DocsTreap();
    var ids := tree.CollectRange(-10, 10, 3);
    assert ids == [];
  }

  method {:verify false} CheckTree(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit, depth: nat) {
    expect depth < 64;
    if node != null {
      expect node.count > 0 && node.count <= node.ids.Length;
      match lower {
        case Unbounded => {}
        case Bounded(bound) => expect bound < node.score;
      }
      match upper {
        case Unbounded => {}
        case Bounded(bound) => expect node.score < bound;
      }
      var index := 1;
      while index < node.count {
        expect node.ids[index - 1] < node.ids[index];
        index := index + 1;
      }
      expect node.size == node.count +
        (if node.left == null then 0 else node.left.size) +
        (if node.right == null then 0 else node.right.size);
      if node.left != null {
        expect node.left.priority <= node.priority;
      }
      if node.right != null {
        expect node.right.priority <= node.priority;
      }
      CheckTree(node.left, lower, Bounded(node.score), depth + 1);
      CheckTree(node.right, Bounded(node.score), upper, depth + 1);
    }
  }

  method {:verify false} CheckHeapPreconditionGap() {
    var tree := new DocsTreap();
    var root := new DocNode(10, 1, 0);
    var left := new DocNode(5, 2, 1);
    root.left := left;
    root.owned := root.localOwned + left.owned;
    tree.Pull(root);
    var result := tree.InsertAt(root, 11, 3, 0, Unbounded, Unbounded);
    expect result.left != null && result.left.priority > result.priority;
  }

  method {:verify false} Main() {
    var bucket := new DocNode(10, 3, 0);
    VerifyBucketLifecycle(bucket);
    var tree := new DocsTreap();
    CheckHeapPreconditionGap();
    tree.Add(20, 7);
    tree.Add(10, 4);
    tree.Add(10, 2);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    tree.Add(30, 8);
    tree.Add(10, 4);
    tree.Add(10, 1);
    tree.Add(10, 3);
    tree.Add(10, 5);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    var ids := tree.CollectRange(10, 20, 3);
    expect ids == [1, 2, 3];
    var count := tree.CountAtMost(10);
    expect count == 5;
    tree.Remove(10, 1);
    tree.Remove(10, 3);
    tree.Remove(10, 5);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    var rank := tree.Rank(10, true, 4);
    expect rank == 1;
    var found, score, id := tree.GetAtRank(1);
    expect found && score == 10 && id == 4;
    tree.Remove(10, 2);
    tree.Remove(30, 8);
    tree.Remove(10, 99);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    rank := tree.Rank(20, false, 0);
    expect rank == 1;
    found, score, id := tree.GetAtRank(1);
    expect found && score == 20 && id == 7;
    found, score, id := tree.GetAtRank(2);
    expect !found;

    var stress := new DocsTreap();
    var index := 0;
    while index < 32 {
      stress.Add(index, index);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index + 1;
    }
    index := 31;
    while index >= 0 {
      stress.Add(index, index + 100);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index - 1;
    }
    index := 0;
    while index < 32 {
      stress.Remove(index, index);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index + 2;
    }
    index := 31;
    while index >= 0 {
      stress.Remove(index, index + 100);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index - 1;
    }
    print "docs treap smoke passed\n";
  }
}