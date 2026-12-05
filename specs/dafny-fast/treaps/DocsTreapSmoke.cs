// Dafny program DocsTreapSmoke.dfy compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

using System;
using System.Numerics;
using System.Collections;
[assembly: DafnyAssembly.DafnySourceAttribute(@"// dafny 4.11.0.0
// Command-line arguments: run specs/dafny-fast/DocsTreapSmoke.dfy --no-verify --allow-warnings -o /bench/smoke
// DocsTreapSmoke.dfy


module FastDocsTreapSmoke {
  method VerifyBucketLifecycle(bucket: DocNode)
    requires bucket.SortedIds()
    requires bucket.count == 1 && bucket.ids.Length == 4 && bucket.ids[0] == 3
    requires bucket.owned == {bucket, bucket.ids}
    modifies bucket, bucket.ids
    decreases bucket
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

  method VerifyRemovalComposition(tree: DocsTreap, node: DocNode?, score: int, id: int)
      returns (result: DocNode?)
    requires tree.GlobalInvariant(node) && tree.GlobalSorted(node)
    modifies tree.GlobalFootprint(node)
    ensures tree.GlobalInvariant(result) && tree.GlobalSorted(result)
    decreases tree, node, score, id
  {
    var first := tree.RemoveAt(node, score, id);
    assert tree.GlobalInvariant(first) && tree.GlobalSorted(first);
    result := tree.RemoveAt(first, score, id);
    assert tree.GlobalInvariant(result) && tree.GlobalSorted(result);
  }

  method {:verify false} CheckTree(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit, depth: nat)
    decreases node, lower, upper, depth
  {
    expect depth < 64, ""expectation violation"";
    if node != null {
      expect node.count > 0 && node.count <= node.ids.Length, ""expectation violation"";
      match lower {
        case {:split false} Unbounded() =>
          {
          }
        case {:split false} Bounded(bound) =>
          expect bound < node.score, ""expectation violation"";
      }
      match upper {
        case {:split false} Unbounded() =>
          {
          }
        case {:split false} Bounded(bound) =>
          expect node.score < bound, ""expectation violation"";
      }
      var index := 1;
      while index < node.count
        decreases node.count - index
      {
        expect node.ids[index - 1] < node.ids[index], ""expectation violation"";
        index := index + 1;
      }
      expect node.size == node.count + (if node.left == null then 0 else node.left.size) + if node.right == null then 0 else node.right.size, ""expectation violation"";
      if node.left != null {
        expect node.left.priority <= node.priority, ""expectation violation"";
      }
      if node.right != null {
        expect node.right.priority <= node.priority, ""expectation violation"";
      }
      CheckTree(node.left, lower, Bounded(node.score), depth + 1);
      CheckTree(node.right, Bounded(node.score), upper, depth + 1);
    }
  }

  method {:verify false} CheckHeapPreconditionGap()
  {
    var tree := new DocsTreap();
    var root := new DocNode(10, 1, 0);
    var left := new DocNode(5, 2, 1);
    root.left := left;
    root.owned := root.localOwned + left.owned;
    tree.Pull(root);
    var result := tree.InsertAt(root, 11, 3, 0, Unbounded, Unbounded);
    expect result.left != null && result.left.priority > result.priority, ""expectation violation"";
  }

  method {:verify false} Main(_noArgsParameter: seq<seq<char>>)
  {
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
    expect ids == [1, 2, 3], ""expectation violation"";
    var count := tree.CountAtMost(10);
    expect count == 5, ""expectation violation"";
    tree.Remove(10, 1);
    tree.Remove(10, 3);
    tree.Remove(10, 5);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    var rank := tree.Rank(10, true, 4);
    expect rank == 1, ""expectation violation"";
    var found, score, id := tree.GetAtRank(1);
    expect found && score == 10 && id == 4, ""expectation violation"";
    tree.Remove(10, 2);
    tree.Remove(30, 8);
    tree.Remove(10, 99);
    CheckTree(tree.root, Unbounded, Unbounded, 0);
    rank := tree.Rank(20, false, 0);
    expect rank == 1, ""expectation violation"";
    found, score, id := tree.GetAtRank(1);
    expect found && score == 20 && id == 7, ""expectation violation"";
    found, score, id := tree.GetAtRank(2);
    expect !found, ""expectation violation"";
    var stress := new DocsTreap();
    var index := 0;
    while index < 32
      decreases 32 - index
    {
      stress.Add(index, index);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index + 1;
    }
    index := 31;
    while index >= 0
      decreases index - 0
    {
      stress.Add(index, index + 100);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index - 1;
    }
    index := 0;
    while index < 32
      decreases 32 - index
    {
      stress.Remove(index, index);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index + 2;
    }
    index := 31;
    while index >= 0
      decreases index - 0
    {
      stress.Remove(index, index + 100);
      CheckTree(stress.root, Unbounded, Unbounded, 0);
      index := index - 1;
    }
    print ""docs treap smoke passed\n"";
  }

  import opened FastDocsTreap
}

module FastDocsTreap {
  ghost function ViewOf(node: DocNode?): TreeView
    reads node
    decreases {node}, node
  {
    if node == null then
      EmptyView
    else
      node.view
  }

  ghost function ViewSize(view: TreeView): nat
    decreases view
  {
    match view
    case EmptyView() =>
      0
    case ViewNode(_ /* _v0 */, _ /* _v1 */, ids, _ /* _v2 */, left, right) =>
      |ids| + ViewSize(left) + ViewSize(right)
  }

  ghost function ViewNodeCount(view: TreeView): nat
    decreases view
  {
    match view
    case EmptyView() =>
      0
    case ViewNode(_ /* _v3 */, _ /* _v4 */, _ /* _v5 */, _ /* _v6 */, left, right) =>
      1 + ViewNodeCount(left) + ViewNodeCount(right)
  }

  ghost predicate ViewIdsSorted(ids: seq<int>)
    decreases ids
  {
    forall left: int, right: int {:trigger ids[right], ids[left]} :: 
      0 <= left < right < |ids| ==>
        ids[left] < ids[right]
  }

  ghost predicate ViewAllLess(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(score, _ /* _v7 */, _ /* _v8 */, _ /* _v9 */, left, right) =>
      score < bound &&
      ViewAllLess(left, bound) &&
      ViewAllLess(right, bound)
  }

  ghost predicate ViewAllGreater(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(score, _ /* _v10 */, _ /* _v11 */, _ /* _v12 */, left, right) =>
      bound < score &&
      ViewAllGreater(left, bound) &&
      ViewAllGreater(right, bound)
  }

  lemma /*{:_inductionTrigger ViewAllLess(view, bound)}*/ /*{:_induction view, bound}*/ ViewAllLessChildren(view: TreeView, bound: int)
    requires ViewAllLess(view, bound)
    ensures match view case EmptyView() => true case ViewNode(score, _ /* _v13 */, _ /* _v14 */, _ /* _v15 */, left, right) => ViewAllLess(left, bound) && ViewAllLess(right, bound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllLess();
      assert ViewAllLess(left, bound) && ViewAllLess(right, bound);
      ViewAllLessChildren(left, bound);
      ViewAllLessChildren(right, bound);
  }

  lemma /*{:_inductionTrigger ViewAllGreater(view, bound)}*/ /*{:_induction view, bound}*/ ViewAllGreaterChildren(view: TreeView, bound: int)
    requires ViewAllGreater(view, bound)
    ensures match view case EmptyView() => true case ViewNode(score, _ /* _v16 */, _ /* _v17 */, _ /* _v18 */, left, right) => ViewAllGreater(left, bound) && ViewAllGreater(right, bound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllGreater();
      assert ViewAllGreater(left, bound) && ViewAllGreater(right, bound);
      ViewAllGreaterChildren(left, bound);
      ViewAllGreaterChildren(right, bound);
  }

  ghost predicate ViewBST(view: TreeView)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(score, _ /* _v19 */, _ /* _v20 */, _ /* _v21 */, left, right) =>
      ViewBST(left) &&
      ViewBST(right) &&
      ViewAllLess(left, score) &&
      ViewAllGreater(right, score)
  }

  lemma /*{:_inductionTrigger ViewShape(view, lower, ScoreLimit.Bounded(bound))}*/ /*{:_induction view, lower, bound}*/ ViewShapeImpliesAllLess(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, bound: int)
    requires ViewShape(view, lower, Bounded(bound))
    ensures ViewAllLess(view, bound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert score < bound;
      ViewShapeImpliesAllLess(left, lower, Bounded(score), bound);
      ViewShapeImpliesAllLess(right, Bounded(score), Bounded(bound), bound);
  }

  lemma /*{:_inductionTrigger ViewShape(view, ScoreLimit.Bounded(lower), upper)}*/ /*{:_induction view, lower, upper}*/ ViewShapeImpliesAllGreater(view: TreeView, lower: int, lowerLimit: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, Bounded(lower), upper)
    ensures ViewAllGreater(view, lower)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert lower < score;
      ViewShapeImpliesAllGreater(left, lower, Bounded(lower), Bounded(score));
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma /*{:_inductionTrigger ViewShape(view, lower, upper)}*/ /*{:_induction view, lower, upper}*/ ViewShapeImpliesBST(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures ViewBST(view)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      ViewShapeChildren(view, lower, upper);
      ViewShapeImpliesBST(left, lower, Bounded(score));
      ViewShapeImpliesBST(right, Bounded(score), upper);
      ViewShapeImpliesAllLess(left, lower, Bounded(score), score);
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma /*{:_inductionTrigger ViewBST(view)}*/ /*{:_induction view}*/ ViewBSTChildren(view: TreeView)
    requires ViewBST(view)
    ensures match view case EmptyView() => true case ViewNode(score, _ /* _v22 */, _ /* _v23 */, _ /* _v24 */, left, right) => ViewBST(left) && ViewBST(right) && ViewAllLess(left, score) && ViewAllGreater(right, score)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewBST();
      assert ViewBST(left) && ViewBST(right);
      ViewBSTChildren(left);
      ViewBSTChildren(right);
  }

  lemma /*{:_inductionTrigger ViewAllGreater(right, score), ViewAllLess(left, score)}*/ /*{:_inductionTrigger TreeView.ViewNode(score, priority, ids, size, left, right)}*/ /*{:_induction score, left, right}*/ ViewBSTNodeChildren(score: int, priority: int, ids: seq<int>, size: nat, left: TreeView, right: TreeView)
    requires ViewBST(ViewNode(score, priority, ids, size, left, right))
    ensures ViewBST(left) && ViewBST(right)
    ensures ViewAllLess(left, score) && ViewAllGreater(right, score)
    decreases score, priority, ids, size, left, right
  {
    reveal ViewBST();
    assert ViewBST(left) && ViewBST(right);
    assert ViewAllLess(left, score) && ViewAllGreater(right, score);
  }

  lemma /*{:_inductionTrigger ViewAllGreater(view, newBound), ViewAllGreater(view, oldBound)}*/ /*{:_induction view, oldBound, newBound}*/ ViewAllGreaterRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllGreater(view, oldBound)
    requires newBound <= oldBound
    ensures ViewAllGreater(view, newBound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert newBound < score;
      ViewAllGreaterRelax(left, oldBound, newBound);
      ViewAllGreaterRelax(right, oldBound, newBound);
  }

  lemma /*{:_inductionTrigger ViewAllLess(view, newBound), ViewAllLess(view, oldBound)}*/ /*{:_induction view, oldBound, newBound}*/ ViewAllLessRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllLess(view, oldBound)
    requires oldBound <= newBound
    ensures ViewAllLess(view, newBound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert score < newBound;
      ViewAllLessRelax(left, oldBound, newBound);
      ViewAllLessRelax(right, oldBound, newBound);
  }

  ghost predicate LowerRelaxed(original: ScoreLimit, relaxed: ScoreLimit)
    decreases original, relaxed
  {
    match original
    case Unbounded() =>
      relaxed.Unbounded?
    case Bounded(bound) =>
      relaxed.Unbounded? || (relaxed.Bounded? && relaxed.score <= bound)
  }

  ghost predicate UpperRelaxed(original: ScoreLimit, relaxed: ScoreLimit)
    decreases original, relaxed
  {
    match original
    case Unbounded() =>
      relaxed.Unbounded?
    case Bounded(bound) =>
      relaxed.Unbounded? || (relaxed.Bounded? && bound <= relaxed.score)
  }

  lemma SplitLowerRelaxed(lower: ScoreLimit, split: int)
    requires AboveLower(split, lower)
    ensures LowerRelaxed(Bounded(split), lower)
    decreases lower, split
  {
    match lower
    case {:split false} Unbounded() =>
    case {:split false} Bounded(bound) =>
      assert bound <= split;
  }

  lemma SplitUpperRelaxed(split: int, upper: ScoreLimit)
    requires BelowUpper(split, upper)
    ensures UpperRelaxed(Bounded(split), upper)
    decreases split, upper
  {
    match upper
    case {:split false} Unbounded() =>
    case {:split false} Bounded(bound) =>
      assert split <= bound;
  }

  lemma ScoreLowerRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures LowerRelaxed(Bounded(larger), Bounded(smaller))
    decreases smaller, larger
  {
    assert smaller <= larger;
  }

  lemma ScoreUpperRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures UpperRelaxed(Bounded(smaller), Bounded(larger))
    decreases smaller, larger
  {
    assert smaller <= larger;
  }

  ghost predicate ViewShape(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(score, _ /* _v25 */, ids, size, left, right) =>
      |ids| > 0 &&
      ViewIdsSorted(ids) &&
      size == |ids| + ViewSize(left) + ViewSize(right) &&
      AboveLower(score, lower) &&
      BelowUpper(score, upper) &&
      ViewShape(left, lower, Bounded(score)) &&
      ViewShape(right, Bounded(score), upper)
  }

  lemma /*{:_inductionTrigger ViewShape(view, lower, upper)}*/ /*{:_induction view, lower, upper}*/ ViewShapeChildren(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures match view case EmptyView() => true case ViewNode(score, _ /* _v26 */, _ /* _v27 */, _ /* _v28 */, left, right) => ViewShape(left, lower, Bounded(score)) && ViewShape(right, Bounded(score), upper)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewShape();
      assert ViewShape(left, lower, Bounded(score));
      assert ViewShape(right, Bounded(score), upper);
      ViewShapeChildren(left, lower, Bounded(score));
      ViewShapeChildren(right, Bounded(score), upper);
  }

  lemma /*{:_inductionTrigger ViewShape(right, ScoreLimit.Bounded(score), upper), ViewShape(left, lower, ScoreLimit.Bounded(score))}*/ /*{:_inductionTrigger ViewShape(TreeView.ViewNode(score, priority, ids, size, left, right), lower, upper)}*/ /*{:_induction left, right, lower, upper}*/ ViewShapeNodeChildren(score: int, priority: int, ids: seq<int>, size: nat, left: TreeView, right: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(ViewNode(score, priority, ids, size, left, right), lower, upper)
    ensures ViewShape(left, lower, Bounded(score))
    ensures ViewShape(right, Bounded(score), upper)
    decreases score, priority, ids, size, left, right, lower, upper
  {
    reveal ViewShape();
    assert ViewShape(left, lower, Bounded(score));
    assert ViewShape(right, Bounded(score), upper);
  }

  ghost predicate ViewHeap(view: TreeView)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(_ /* _v29 */, priority, _ /* _v30 */, _ /* _v31 */, left, right) =>
      (match left case EmptyView() => true case ViewNode(_ /* _v32 */, childPriority, _ /* _v33 */, _ /* _v34 */, _ /* _v35 */, _ /* _v36 */) => childPriority <= priority) &&
      (match right case EmptyView() => true case ViewNode(_ /* _v37 */, childPriority, _ /* _v38 */, _ /* _v39 */, _ /* _v40 */, _ /* _v41 */) => childPriority <= priority) &&
      ViewHeap(left) &&
      ViewHeap(right)
  }

  ghost predicate ViewRootAtMost(view: TreeView, bound: int)
    decreases view, bound
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(_ /* _v42 */, priority, _ /* _v43 */, _ /* _v44 */, _ /* _v45 */, _ /* _v46 */) =>
      priority <= bound
  }

  ghost predicate ViewAllPrioritiesAtMost(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView() =>
      true
    case ViewNode(_ /* _v47 */, priority, _ /* _v48 */, _ /* _v49 */, left, right) =>
      priority <= bound &&
      ViewAllPrioritiesAtMost(left, bound) &&
      ViewAllPrioritiesAtMost(right, bound)
  }

  lemma /*{:_inductionTrigger ViewAllPrioritiesAtMost(view, bound)}*/ /*{:_inductionTrigger ViewRootAtMost(view, bound)}*/ /*{:_induction view, bound}*/ ViewHeapImpliesPriorityBound(view: TreeView, bound: int)
    requires ViewHeap(view)
    requires ViewRootAtMost(view, bound)
    ensures ViewAllPrioritiesAtMost(view, bound)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(_ /* _v50 */, priority, _ /* _v51 */, _ /* _v52 */, left, right) =>
      reveal ViewHeap();
      assert priority <= bound;
      if left != EmptyView {
        assert ViewRootAtMost(left, priority);
        ViewHeapImpliesPriorityBound(left, bound);
      }
      if right != EmptyView {
        assert ViewRootAtMost(right, priority);
        ViewHeapImpliesPriorityBound(right, bound);
      }
  }

  lemma /*{:_inductionTrigger ViewJoin(leftView, rightView)}*/ /*{:_induction leftView, rightView}*/ ViewJoinPreservesHeap(leftView: TreeView, rightView: TreeView)
    requires ViewHeap(leftView) && ViewHeap(rightView)
    ensures ViewHeap(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case {:split false} EmptyView() =>
      case {:split false} ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesHeap(leftRight, rightView);
          ViewHeapImpliesPriorityBound(leftRight, leftPriority);
          ViewHeapImpliesPriorityBound(rightView, leftPriority);
          reveal ViewHeap();
          assert ViewHeap(ViewJoin(leftRight, rightView));
        } else {
          ViewJoinPreservesHeap(leftView, rightLeft);
          ViewHeapImpliesPriorityBound(leftView, rightPriority);
          ViewHeapImpliesPriorityBound(rightLeft, rightPriority);
          reveal ViewHeap();
          assert ViewHeap(ViewJoin(leftView, rightLeft));
        }
  }

  ghost function ViewJoin(leftView: TreeView, rightView: TreeView): TreeView
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView() =>
      rightView
    case ViewNode(leftScore, leftPriority, leftIds, _ /* _v53 */, leftLeft, leftRight) =>
      match rightView
      case EmptyView() =>
        leftView
      case ViewNode(rightScore, rightPriority, rightIds, _ /* _v54 */, rightLeft, rightRight) =>
        if leftPriority > rightPriority then
          ghost var joinedRight: TreeView := ViewJoin(leftRight, rightView);
          ViewNode(leftScore, leftPriority, leftIds, |leftIds| + ViewSize(leftLeft) + ViewSize(joinedRight), leftLeft, joinedRight)
        else
          ghost var joinedLeft: TreeView := ViewJoin(leftView, rightLeft); ViewNode(rightScore, rightPriority, rightIds, |rightIds| + ViewSize(joinedLeft) + ViewSize(rightRight), joinedLeft, rightRight)
  }

  lemma /*{:_inductionTrigger ViewAllLess(ViewJoin(leftView, rightView), bound)}*/ /*{:_induction leftView, rightView, bound}*/ ViewJoinPreservesAllLess(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllLess(leftView, bound) && ViewAllLess(rightView, bound)
    ensures ViewAllLess(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(_ /* _v55 */, leftPriority, _ /* _v56 */, _ /* _v57 */, leftLeft, leftRight) =>
      match rightView
      case {:split false} EmptyView() =>
      case {:split false} ViewNode(_ /* _v58 */, rightPriority, _ /* _v59 */, _ /* _v60 */, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllLess(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllLess(leftView, rightLeft, bound);
        }
  }

  lemma /*{:_inductionTrigger ViewAllGreater(ViewJoin(leftView, rightView), bound)}*/ /*{:_induction leftView, rightView, bound}*/ ViewJoinPreservesAllGreater(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllGreater(leftView, bound) && ViewAllGreater(rightView, bound)
    ensures ViewAllGreater(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(_ /* _v61 */, leftPriority, _ /* _v62 */, _ /* _v63 */, leftLeft, leftRight) =>
      match rightView
      case {:split false} EmptyView() =>
      case {:split false} ViewNode(_ /* _v64 */, rightPriority, _ /* _v65 */, _ /* _v66 */, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllGreater(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllGreater(leftView, rightLeft, bound);
        }
  }

  lemma /*{:_inductionTrigger ViewJoin(leftView, rightView), ViewAllGreater(rightView, split)}*/ /*{:_inductionTrigger ViewAllGreater(rightView, split), ViewAllLess(leftView, split)}*/ /*{:_induction leftView, rightView, split}*/ ViewJoinPreservesBST(leftView: TreeView, rightView: TreeView, split: int)
    requires ViewBST(leftView) && ViewBST(rightView)
    requires ViewAllLess(leftView, split) && ViewAllGreater(rightView, split)
    ensures ViewBST(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case {:split false} EmptyView() =>
      ViewBSTChildren(rightView);
    case {:split false} ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case {:split false} EmptyView() =>
        ViewBSTChildren(leftView);
      case {:split false} ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewBSTNodeChildren(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight);
          ViewBSTNodeChildren(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight);
          ViewJoinPreservesBST(leftRight, rightView, split);
          ViewBSTChildren(leftView);
          ViewAllGreaterRelax(rightView, split, leftScore);
          ViewJoinPreservesAllGreater(leftRight, rightView, leftScore);
        } else {
          ViewBSTNodeChildren(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight);
          ViewBSTNodeChildren(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight);
          ViewJoinPreservesBST(leftView, rightLeft, split);
          ViewBSTChildren(rightView);
          ViewAllLessRelax(leftView, split, rightScore);
          ViewJoinPreservesAllLess(leftView, rightLeft, rightScore);
        }
  }

  lemma /*{:_inductionTrigger ViewShape(view, relaxed, upper), LowerRelaxed(lower, relaxed)}*/ /*{:_inductionTrigger LowerRelaxed(lower, relaxed), ViewShape(view, lower, upper)}*/ /*{:_induction view, lower, upper, relaxed}*/ ViewShapeRelaxLower(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires LowerRelaxed(lower, relaxed)
    ensures ViewShape(view, relaxed, upper)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert AboveLower(score, relaxed);
      ViewShapeRelaxLower(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxLower(right, Bounded(score), upper, relaxed);
  }

  lemma /*{:_inductionTrigger ViewShape(view, lower, relaxed), UpperRelaxed(upper, relaxed)}*/ /*{:_inductionTrigger UpperRelaxed(upper, relaxed), ViewShape(view, lower, upper)}*/ /*{:_induction view, lower, upper, relaxed}*/ ViewShapeRelaxUpper(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires UpperRelaxed(upper, relaxed)
    ensures ViewShape(view, lower, relaxed)
    decreases view
  {
    match view
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(score, priority, ids, size, left, right) =>
      assert BelowUpper(score, relaxed);
      ViewShapeRelaxUpper(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxUpper(right, Bounded(score), upper, relaxed);
  }

  lemma /*{:_inductionTrigger ViewJoin(leftView, rightView)}*/ /*{:_induction leftView, rightView}*/ ViewJoinPreservesSize(leftView: TreeView, rightView: TreeView)
    ensures ViewSize(ViewJoin(leftView, rightView)) == ViewSize(leftView) + ViewSize(rightView)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case {:split false} EmptyView() =>
    case {:split false} ViewNode(_ /* _v67 */, leftPriority, _ /* _v68 */, _ /* _v69 */, _ /* _v70 */, leftRight) =>
      match rightView
      case {:split false} EmptyView() =>
      case {:split false} ViewNode(_ /* _v71 */, rightPriority, _ /* _v72 */, _ /* _v73 */, rightLeft, _ /* _v74 */) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesSize(leftRight, rightView);
        } else {
          ViewJoinPreservesSize(leftView, rightLeft);
        }
  }

  lemma /*{:_inductionTrigger TreeView.ViewNode(score, priority, ids, 0, leftView, oldRightView), ViewSize(ViewJoin(oldRightView, rightView))}*/ /*{:_inductionTrigger ViewSize(ViewJoin(oldRightView, rightView)), ViewSize(leftView)}*/ /*{:_induction leftView, oldRightView, rightView}*/ ViewJoinRewireLeft(score: int, priority: int, ids: seq<int>, leftView: TreeView, oldRightView: TreeView, rightView: TreeView)
    requires oldRightView != EmptyView
    requires rightView != EmptyView
    requires priority > match rightView case EmptyView() => 0 case ViewNode(_ /* _v75 */, p, _ /* _v76 */, _ /* _v77 */, _ /* _v78 */, _ /* _v79 */) => p
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(ViewJoin(oldRightView, rightView)), leftView, ViewJoin(oldRightView, rightView)) == ViewJoin(ViewNode(score, priority, ids, 0, leftView, oldRightView), rightView)
    decreases score, priority, ids, leftView, oldRightView, rightView
  {
    reveal ViewJoin();
  }

  lemma /*{:_inductionTrigger TreeView.ViewNode(score, priority, ids, 0, leftView, TreeView.EmptyView), ViewSize(rightView)}*/ /*{:_inductionTrigger ViewSize(rightView), ViewSize(leftView)}*/ /*{:_induction leftView, rightView}*/ ViewJoinRewireLeftEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires rightView != EmptyView
    requires priority > match rightView case EmptyView() => 0 case ViewNode(_ /* _v80 */, p, _ /* _v81 */, _ /* _v82 */, _ /* _v83 */, _ /* _v84 */) => p
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) == ViewJoin(ViewNode(score, priority, ids, 0, leftView, EmptyView), rightView)
    decreases score, priority, ids, leftView, rightView
  {
    reveal ViewJoin();
  }

  lemma /*{:_inductionTrigger ViewJoin(leftView, TreeView.ViewNode(score, priority, ids, 0, oldRightView, rightView))}*/ /*{:_inductionTrigger ViewSize(rightView), ViewSize(ViewJoin(leftView, oldRightView))}*/ /*{:_induction leftView, oldRightView, rightView}*/ ViewJoinRewireRight(score: int, priority: int, ids: seq<int>, leftView: TreeView, oldRightView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires match leftView case EmptyView() => true case ViewNode(_ /* _v85 */, p, _ /* _v86 */, _ /* _v87 */, _ /* _v88 */, _ /* _v89 */) => p <= priority
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(ViewJoin(leftView, oldRightView)) + ViewSize(rightView), ViewJoin(leftView, oldRightView), rightView) == ViewJoin(leftView, ViewNode(score, priority, ids, 0, oldRightView, rightView))
    decreases score, priority, ids, leftView, oldRightView, rightView
  {
    reveal ViewJoin();
    match leftView
    case {:split false} ViewNode(_ /* _v90 */, leftPriority, _ /* _v91 */, _ /* _v92 */, _ /* _v93 */, _ /* _v94 */) =>
      assert leftPriority <= priority;
      assert !(leftPriority > priority);
  }

  lemma /*{:_inductionTrigger TreeView.ViewNode(score, priority, ids, 0, TreeView.EmptyView, rightView), ViewSize(leftView)}*/ /*{:_inductionTrigger ViewSize(rightView), ViewSize(leftView)}*/ /*{:_induction leftView, rightView}*/ ViewJoinRewireRightEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires priority >= match leftView case EmptyView() => 0 case ViewNode(_ /* _v95 */, p, _ /* _v96 */, _ /* _v97 */, _ /* _v98 */, _ /* _v99 */) => p
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) == ViewJoin(leftView, ViewNode(score, priority, ids, 0, EmptyView, rightView))
    decreases score, priority, ids, leftView, rightView
  {
    reveal ViewJoin();
  }

  ghost predicate AboveLower(score: int, lower: ScoreLimit)
    decreases score, lower
  {
    match lower
    case Unbounded() =>
      true
    case Bounded(bound) =>
      bound < score
  }

  ghost predicate BelowUpper(score: int, upper: ScoreLimit)
    decreases score, upper
  {
    match upper
    case Unbounded() =>
      true
    case Bounded(bound) =>
      score < bound
  }

  lemma DisjointSetExcludes(left: set<object>, right: set<object>, item: object)
    requires left * right == {}
    requires item in left
    ensures item !in right
    decreases left, right, item
  {
    if item in right {
      assert item in left * right;
      assert false;
    }
  }

  datatype ScoreLimit = Unbounded | Bounded(score: int)

  datatype TreeView = EmptyView | ViewNode(viewScore: int, viewPriority: int, viewIds: seq<int>, viewSize: nat, leftView: TreeView, rightView: TreeView)

  class DocNode {
    var score: int
    var priority: int
    var ids: array<int>
    var count: nat
    var size: nat
    var left: DocNode?
    var right: DocNode?
    ghost var owned: set<object>
    ghost var localOwned: set<object>
    ghost var created: set<object>
    ghost var view: TreeView

    ghost predicate SortedIds()
      reads this, this.ids
      decreases {this, this.ids}
    {
      0 < this.ids.Length &&
      this.count <= this.ids.Length &&
      forall left: int, right: int {:trigger this.ids[right], this.ids[left]} :: 
        0 <= left < right < this.count ==>
          this.ids[left] < this.ids[right]
    }

    constructor (score: int, id: int, priority: int)
      ensures this.score == score && this.priority == priority
      ensures this.count == 1 && this.size == 1
      ensures this.ids.Length == 4
      ensures this.ids[0] == id
      ensures this.SortedIds()
      ensures this.left == null && this.right == null
      ensures this.owned == {this, this.ids}
      ensures this.localOwned == this.owned
      ensures this.created == {}
      ensures this.view == ViewNode(score, priority, [id], 1, EmptyView, EmptyView)
      ensures fresh(this.ids)
      decreases score, id, priority
    {
      this.score := score;
      this.priority := priority;
      var initialIds := new int[4];
      initialIds[0] := id;
      this.ids := initialIds;
      this.count := 1;
      this.size := 1;
      this.left := null;
      this.right := null;
      this.owned := {this, this.ids};
      this.localOwned := this.owned;
      this.created := {};
      this.view := ViewNode(score, priority, [id], 1, EmptyView, EmptyView);
    }

    method {:isolate_assertions} LowerBound(id: int) returns (position: nat)
      requires this.SortedIds()
      ensures position <= this.count
      ensures forall index: int {:trigger this.ids[index]} :: 0 <= index < position ==> this.ids[index] < id
      ensures forall index: int {:trigger this.ids[index]} :: position <= index < this.count ==> id <= this.ids[index]
      decreases id
    {
      var low := 0;
      var high := this.count;
      while low < high
        invariant 0 <= low <= high <= this.count <= this.ids.Length
        invariant forall index: int {:trigger this.ids[index]} :: 0 <= index < low ==> this.ids[index] < id
        invariant forall index: int {:trigger this.ids[index]} :: high <= index < this.count ==> id <= this.ids[index]
        decreases high - low
      {
        var mid := (low + high) / 2;
        if this.ids[mid] < id {
          low := mid + 1;
        } else {
          high := mid;
        }
      }
      position := low;
    }

    method {:isolate_assertions} InsertId(id: int)
      requires this.SortedIds()
      requires this.ids in this.owned
      requires this.ids in this.localOwned
      modifies this`ids, this`count, this`owned, this`localOwned, this`created, this.ids
      ensures this.SortedIds()
      ensures id in this.ids[..this.count]
      ensures this.count == old(this.count) || this.count == old(this.count) + 1
      ensures forall existing: int {:trigger existing in this.ids[..this.count]} {:trigger existing in old(this.ids[..this.count])} :: existing in old(this.ids[..this.count]) ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count) + 1
      ensures this.ids.Length >= old(this.ids.Length)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> this.ids.Length > old(this.ids.Length)
      ensures id in old(this.ids[..this.count]) || old(this.count) < old(this.ids.Length) ==> this.ids == old(this.ids)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> fresh(this.ids)
      ensures this.localOwned == old(this.localOwned) + this.created
      ensures this.owned == old(this.owned) + this.created
      ensures this.ids in this.localOwned
      ensures forall obj: object {:trigger obj in this.created} :: obj in this.created ==> fresh(obj)
      decreases id
    {
      ghost var before := this.ids[..this.count];
      ghost var oldArray := this.ids;
      ghost var oldOwned := this.owned;
      ghost var oldLocalOwned := this.localOwned;
      this.created := {};
      var position := this.LowerBound(id);
      if position < this.count && this.ids[position] == id {
        assert this.SortedIds();
        assert this.ids == old(this.ids);
        assert this.owned == old(this.owned);
        assert this.localOwned == old(this.localOwned);
        assert this.created == {};
        return;
      }
      assert forall index: int {:trigger this.ids[index]} :: 0 <= index < position ==> this.ids[index] < id;
      assert forall index: int {:trigger this.ids[index]} :: position <= index < this.count ==> id < this.ids[index];
      var target := this.ids;
      var grows := this.count == this.ids.Length;
      if grows {
        var activeCount := this.count;
        var oldIds := this.ids;
        var expanded := new int[2 * oldIds.Length];
        var copyIndex := 0;
        while copyIndex < activeCount
          invariant 0 <= copyIndex <= activeCount <= oldIds.Length
          invariant oldIds[..activeCount] == before
          invariant expanded[..copyIndex] == before[..copyIndex]
          decreases activeCount - copyIndex
          modifies expanded
        {
          expanded[copyIndex] := oldIds[copyIndex];
          copyIndex := copyIndex + 1;
        }
        this.ids := expanded;
        target := expanded;
      }
      assert target[..this.count] == before;
      assert this.count < target.Length;
      var index := this.count;
      while index > position
        invariant position <= index <= this.count
        invariant this.count == |before| && this.count < target.Length
        invariant target[..position] == before[..position]
        invariant forall offset: int {:trigger before[offset]} {:trigger target[offset]} :: position <= offset < index ==> target[offset] == before[offset]
        invariant forall offset: int {:trigger target[offset]} :: index < offset <= this.count ==> target[offset] == before[offset - 1]
        invariant forall offset: int {:trigger before[offset]} :: 0 <= offset < position ==> before[offset] < id
        invariant forall offset: int {:trigger before[offset]} :: position <= offset < this.count ==> id < before[offset]
        decreases index - position
      {
        assert target[index - 1] == before[index - 1];
        target[index] := target[index - 1];
        index := index - 1;
      }
      assert forall offset: int {:trigger target[offset]} :: position < offset <= this.count ==> target[offset] == before[offset - 1];
      target[position] := id;
      this.ids := target;
      if grows {
        assert oldArray in oldOwned;
        assert fresh(target);
        this.localOwned := oldLocalOwned + {target};
        this.owned := oldOwned + {target};
        this.created := {target};
        assert target !in oldOwned;
      } else {
        assert target == oldArray;
        this.owned := oldOwned;
        this.localOwned := oldLocalOwned;
        this.created := {};
      }
      assert this.ids == target;
      assert oldArray == old(this.ids);
      assert oldOwned == old(this.owned);
      assert this.owned == oldOwned + this.created;
      assert forall obj: object {:trigger obj in this.created} :: obj in this.created ==> fresh(obj);
      this.count := this.count + 1;
      assert this.SortedIds() by {
        forall left: int, right: int | 0 <= left < right < this.count
          ensures this.ids[left] < this.ids[right]
        {
          if right < position {
            assert this.ids[left] == before[left];
            assert this.ids[right] == before[right];
          } else if left == position {
            assert this.ids[left] == id;
            assert id < before[right - 1];
            assert this.ids[right] == before[right - 1];
          } else if right == position {
            assert this.ids[right] == id;
            assert before[left] < id;
            assert this.ids[left] == before[left];
          } else if left < position {
            assert this.ids[left] == before[left];
            assert this.ids[right] == before[right - 1];
            assert before[left] < id;
            assert id < before[right - 1];
          } else {
            assert this.ids[left] == before[left - 1];
            assert this.ids[right] == before[right - 1];
          }
        }
      }
      assert forall existing: int {:trigger existing in this.ids[..this.count]} {:trigger existing in before} :: existing in before ==> existing in this.ids[..this.count] by {
        forall existing: int | existing in before
          ensures existing in this.ids[..this.count]
        {
          ghost var oldIndex :| 0 <= oldIndex < |before| && before[oldIndex] == existing;
          if oldIndex < position {
            assert 0 <= oldIndex < position;
            assert target[..position] == before[..position];
            assert target[oldIndex] == before[oldIndex];
          } else {
            assert target[oldIndex + 1] == before[oldIndex];
          }
        }
      }
    }

    method {:isolate_assertions} RemoveId(id: int)
      requires this.SortedIds()
      modifies this, this.ids
      ensures this.SortedIds()
      ensures this.count == old(this.count) || this.count + 1 == old(this.count)
      ensures id !in this.ids[..this.count]
      ensures forall existing: int {:trigger existing in this.ids[..this.count]} {:trigger existing in old(this.ids[..this.count])} :: existing in old(this.ids[..this.count]) && existing != id ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count + 1 == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures this.ids == old(this.ids)
      ensures this.score == old(this.score) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.size == old(this.size) && this.view == old(this.view)
      ensures this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
      decreases id
    {
      ghost var before := this.ids[..this.count];
      var position := this.LowerBound(id);
      if position == this.count || this.ids[position] != id {
        assert forall index: int {:trigger this.ids[index]} :: 0 <= index < this.count ==> this.ids[index] != id;
        assert this.SortedIds();
        return;
      }
      var target := this.ids;
      var index := position;
      while index + 1 < this.count
        invariant position <= index < this.count
        invariant this.count == |before| && this.count <= target.Length
        invariant target == this.ids
        invariant this.score == old(this.score) && this.priority == old(this.priority)
        invariant this.left == old(this.left) && this.right == old(this.right)
        invariant this.size == old(this.size) && this.view == old(this.view)
        invariant this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
        invariant forall offset: int {:trigger before[offset]} {:trigger target[offset]} :: 0 <= offset < position ==> target[offset] == before[offset]
        invariant forall offset: int {:trigger target[offset]} :: position <= offset < index ==> target[offset] == before[offset + 1]
        invariant forall offset: int {:trigger before[offset]} {:trigger target[offset]} :: index < offset < this.count ==> target[offset] == before[offset]
        decreases this.count - (index + 1)
      {
        target[index] := target[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
      assert this.SortedIds() by {
        forall left: int, right: int | 0 <= left < right < this.count
          ensures this.ids[left] < this.ids[right]
        {
          if right < position {
            assert target[left] == before[left];
            assert target[right] == before[right];
          } else if left < position {
            assert target[left] == before[left];
            assert target[right] == before[right + 1];
            assert before[left] < before[position];
            assert before[position] < before[right + 1];
          } else {
            assert target[left] == before[left + 1];
            assert target[right] == before[right + 1];
          }
        }
      }
      assert forall offset: int {:trigger this.ids[offset]} :: 0 <= offset < this.count ==> this.ids[offset] != id by {
        forall offset: int | 0 <= offset < this.count
          ensures this.ids[offset] != id
        {
          if offset < position {
            assert target[offset] == before[offset];
            assert before[offset] < id;
          } else {
            assert target[offset] == before[offset + 1];
            assert id < before[offset + 1];
          }
        }
      }
      assert forall existing: int {:trigger existing in this.ids[..this.count]} {:trigger existing in before} :: existing in before && existing != id ==> existing in this.ids[..this.count] by {
        forall existing: int | existing in before && existing != id
          ensures existing in this.ids[..this.count]
        {
          ghost var oldIndex :| 0 <= oldIndex < |before| && before[oldIndex] == existing;
          if oldIndex < position {
            assert target[oldIndex] == before[oldIndex];
          } else {
            assert position < oldIndex;
            assert target[oldIndex - 1] == before[oldIndex];
          }
        }
      }
    }
  }

  class DocsTreap {
    var root: DocNode?

    constructor ()
    {
      this.root := null;
    }

    function Size(node: DocNode?): nat
      reads node
      decreases {node}, node
    {
      if node == null then
        0
      else
        node.size
    }

    ghost function Owned(node: DocNode?): set<object>
      reads node
      decreases {node}, node
    {
      if node == null then
        {}
      else
        node.owned
    }

    ghost predicate LocalOwnership(node: DocNode)
      reads node, node.owned + {node.ids}
      decreases node.owned + {node.ids} + {node}, node
    {
      node.count > 0 &&
      node.count <= node.ids.Length &&
      node.left != node &&
      node.right != node &&
      node in node.localOwned &&
      node.ids in node.localOwned &&
      node.localOwned <= node.owned &&
      (node.left == null || node.left in node.owned) &&
      (node.right == null || node.right in node.owned) &&
      Owned(node.left) <= node.owned &&
      Owned(node.right) <= node.owned &&
      node.owned == node.localOwned + Owned(node.left) + Owned(node.right) &&
      node.localOwned * Owned(node.left) == {} &&
      node.localOwned * Owned(node.right) == {} &&
      node !in Owned(node.left) &&
      node.ids !in Owned(node.left) &&
      node !in Owned(node.right) &&
      node.ids !in Owned(node.right) &&
      Owned(node.left) * Owned(node.right) == {} &&
      node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
    }

    ghost predicate TreeStructure(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Size(node)
    {
      node == null || (LocalOwnership(node) && ViewShape(node.view, lower, upper) && TreeStructure(node.left, lower, Bounded(node.score)) && TreeStructure(node.right, Bounded(node.score), upper))
    }

    lemma /*{:_inductionTrigger this.TreeStructure(root, lower, upper)}*/ /*{:_induction this, root, lower, upper}*/ OwnedSetMonotone(root: DocNode, child: DocNode, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(root, lower, upper)
      requires child == root.left || child == root.right
      ensures LocalOwnership(child)
      decreases root, child, lower, upper
    {
      reveal TreeStructure();
      reveal LocalOwnership();
      if root.left == child {
        assert TreeStructure(root.left, lower, Bounded(root.score));
        assert LocalOwnership(child);
      } else {
        assert root.right == child;
        assert TreeStructure(root.right, Bounded(root.score), upper);
        assert LocalOwnership(child);
      }
    }

    ghost predicate TreeSizes(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(node, lower, upper)
      reads node
      decreases Size(node)
    {
      node == null || (ViewSize(node.view) == node.size && TreeSizes(node.left, lower, Bounded(node.score)) && TreeSizes(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeShape(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else {node, node.ids} + (if node.left == null then {} else {node.left}) + if node.right == null then {} else {node.right}
      decreases (if node == null then {} else {node, node.ids} + (if node.left == null then {} else {node.left}) + if node.right == null then {} else {node.right}) + {node}, node, lower, upper
    {
      TreeStructure(node, lower, upper) &&
      TreeSizes(node, lower, upper)
    }

    ghost predicate TreeHeap(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      reads node
      decreases {node}, node, lower, upper
    {
      node == null || ViewHeap(node.view)
    }

    ghost predicate GlobalStructure(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Size(node)
    {
      node == null || (LocalOwnership(node) && node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right)) && ViewBST(node.view) && GlobalStructure(node.left) && GlobalStructure(node.right))
    }

    ghost predicate GlobalSizes(node: DocNode?)
      requires GlobalStructure(node)
      reads node
      decreases Size(node)
    {
      node == null || (ViewSize(node.view) == node.size && GlobalSizes(node.left) && GlobalSizes(node.right))
    }

    ghost predicate GlobalHeap(node: DocNode?)
      requires GlobalStructure(node)
      reads node
      decreases Size(node)
    {
      node == null || (ViewHeap(node.view) && GlobalHeap(node.left) && GlobalHeap(node.right))
    }

    ghost predicate GlobalInvariant(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases (if node == null then {} else node.owned + {node.ids}) + {node}, node
    {
      GlobalStructure(node) &&
      GlobalSizes(node) &&
      GlobalHeap(node)
    }

    ghost function GlobalFootprint(node: DocNode?): set<object>
      requires GlobalInvariant(node)
      reads node
      decreases {node}, node
    {
      if node == null then
        {}
      else
        node.owned
    }

    lemma GlobalChildren(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalInvariant(node.left) && GlobalInvariant(node.right)
      decreases node
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        assert GlobalInvariant(node.left);
        assert GlobalInvariant(node.right);
      }
    }

    lemma GlobalSizeView(node: DocNode?)
      requires GlobalInvariant(node)
      ensures ViewSize(ViewOf(node)) == Size(node)
      decreases node
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        assert ViewSize(ViewOf(node)) == Size(node);
      }
    }

    lemma GlobalChildrenDisjoint(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalFootprint(node.left) * GlobalFootprint(node.right) == {}
      decreases node
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal LocalOwnership();
        assert GlobalFootprint(node.left) * GlobalFootprint(node.right) == {};
      }
    }

    ghost predicate GlobalSorted(node: DocNode?)
      requires GlobalInvariant(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Size(node)
    {
      node == null || (node.SortedIds() && GlobalSorted(node.left) && GlobalSorted(node.right))
    }

    lemma /*{:_inductionTrigger this.GlobalSorted(node.right)}*/ /*{:_inductionTrigger this.GlobalSorted(node.left)}*/ /*{:_inductionTrigger this.GlobalInvariant(node)}*/ /*{:_induction this, node}*/ GlobalSortedChildren(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures node != null ==> GlobalSorted(node.left) && GlobalSorted(node.right)
      decreases node
    {
      if node != null {
        reveal GlobalSorted();
      }
    }

    ghost predicate TreeInvariant(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads *
      decreases {}, node, lower, upper
    {
      TreeShape(node, lower, upper) &&
      TreeHeap(node, lower, upper)
    }

    lemma TreeShapeChildren(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      ensures node != null ==> TreeShape(node.left, lower, Bounded(node.score)) && TreeShape(node.right, Bounded(node.score), upper)
      decreases node, lower, upper
    {
      if node != null {
        reveal TreeShape();
        reveal TreeStructure();
        reveal LocalOwnership();
        reveal ViewShape();
        assert ViewShape(node.view, lower, upper);
        if node.left != null {
          OwnedSetMonotone(node, node.left, lower, upper);
          assert ViewShape(node.left.view, lower, Bounded(node.score));
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeSizes(node.left, lower, Bounded(node.score));
        }
        if node.right != null {
          OwnedSetMonotone(node, node.right, lower, upper);
          assert ViewShape(node.right.view, Bounded(node.score), upper);
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeSizes(node.right, Bounded(node.score), upper);
        }
      }
    }

    ghost function TreeFootprint(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit): set<object>
      requires TreeShape(node, lower, upper)
      reads node
      decreases {node}, node, lower, upper
    {
      if node == null then
        {}
      else
        node.owned
    }

    method Pull(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      modifies node
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
      ensures old(node.left != node && node.right != node && ViewSize(ViewOf(node.left)) == Size(node.left) && ViewSize(ViewOf(node.right)) == Size(node.right)) ==> node.size == ViewSize(node.view)
      decreases node
    {
      node.size := node.count + Size(node.left) + Size(node.right);
      node.view := ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
    }

    method PullSynced(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      requires ViewSize(ViewOf(node.left)) == Size(node.left)
      requires ViewSize(ViewOf(node.right)) == Size(node.right)
      modifies node
      ensures node.count <= node.ids.Length
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures ViewOf(node.left) == old(ViewOf(node.left)) && ViewOf(node.right) == old(ViewOf(node.right))
      ensures node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.size == ViewSize(node.view)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
      decreases node
    {
      this.Pull(node);
      reveal ViewSize();
      assert node.size == ViewSize(node.view);
    }

    method RotateRight(node: DocNode, lower: ScoreLimit, upper: ScoreLimit)
        returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.left != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.left.right))
      requires node.left != node && node.left.right != node && node.right != node
      requires node.left.left != node.left
      requires node.left.right != node.left && node.right != node.left
      modifies node, node.left
      ensures root == old(node.left)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      decreases node, lower, upper
    {
      var pivot: DocNode := node.left;
      assert pivot != null;
      ghost var nodeScore := node.score;
      ghost var pivotScore := pivot.score;
      assert pivotScore < nodeScore;
      assert TreeStructure(pivot, lower, Bounded(nodeScore));
      assert TreeSizes(pivot, lower, Bounded(nodeScore));
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeSizes(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeSizes(pivot.right, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), upper);
      assert TreeSizes(node.right, Bounded(nodeScore), upper);
      assert Owned(pivot.right) <= Owned(pivot);
      assert Owned(pivot) * Owned(node.right) == {};
      assert pivot in pivot.localOwned;
      assert pivot.ids in pivot.localOwned;
      assert pivot.localOwned * Owned(pivot.right) == {};
      DisjointSetExcludes(pivot.localOwned, Owned(pivot.right), pivot);
      DisjointSetExcludes(pivot.localOwned, Owned(pivot.right), pivot.ids);
      var middle := pivot.right;
      var oldRight := node.right;
      var oldLeft := pivot.left;
      assert TreeSizes(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeSizes(oldRight, Bounded(nodeScore), upper);
      assert TreeSizes(oldLeft, lower, Bounded(pivotScore));
      assert pivot in Owned(pivot);
      assert node.localOwned * Owned(pivot) == {};
      assert Owned(pivot) * node.localOwned == {};
      DisjointSetExcludes(Owned(pivot), node.localOwned, pivot);
      DisjointSetExcludes(Owned(pivot), node.localOwned, pivot.ids);
      assert Owned(pivot) * Owned(oldRight) == {};
      DisjointSetExcludes(Owned(pivot), Owned(oldRight), pivot);
      DisjointSetExcludes(Owned(pivot), Owned(oldRight), pivot.ids);
      assert node !in Owned(oldRight) && pivot !in Owned(oldRight);
      node.left := middle;
      pivot.right := node;
      assert node.left == middle && node.right == oldRight && pivot.left == oldLeft;
      assert TreeStructure(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(oldRight, Bounded(nodeScore), upper);
      assert TreeStructure(oldLeft, lower, Bounded(pivotScore));
      this.Pull(node);
      node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      assert pivot !in node.localOwned && pivot.ids !in node.localOwned;
      assert pivot !in Owned(middle) && pivot.ids !in Owned(middle);
      assert pivot !in Owned(oldRight) && pivot.ids !in Owned(oldRight);
      assert pivot !in node.owned;
      assert TreeSizes(node, Bounded(pivotScore), upper);
      assert node in node.owned && node.ids in node.owned;
      assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
      assert node !in Owned(node.left) && node.ids !in Owned(node.left);
      assert node !in Owned(node.right) && node.ids !in Owned(node.right);
      assert Owned(node.left) * Owned(node.right) == {};
      assert node.score == nodeScore && pivot.score == pivotScore;
      assert AboveLower(nodeScore, Bounded(pivotScore)) && BelowUpper(nodeScore, upper);
      assert TreeStructure(node.left, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), upper);
      assert TreeStructure(node, Bounded(pivotScore), upper);
      this.Pull(pivot);
      pivot.owned := pivot.localOwned + Owned(pivot.left) + Owned(pivot.right);
      assert pivot in pivot.owned && pivot.ids in pivot.owned;
      assert Owned(pivot.left) <= pivot.owned && Owned(pivot.right) <= pivot.owned;
      assert pivot !in Owned(pivot.left) && pivot.ids !in Owned(pivot.left);
      assert pivot !in Owned(pivot.right) && pivot.ids !in Owned(pivot.right);
      assert Owned(pivot.left) * Owned(pivot.right) == {};
      assert pivot.score == pivotScore;
      assert AboveLower(pivotScore, lower) && BelowUpper(pivotScore, upper);
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), upper);
      root := pivot;
      assert TreeStructure(pivot, lower, upper);
      assert TreeStructure(root, lower, upper);
    }

    method RotateLeft(node: DocNode, lower: ScoreLimit, upper: ScoreLimit)
        returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.right != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.right.left))
      requires node.right != node && node.right.left != node && node.left != node
      requires node.right.right != node.right
      requires node.right.left != node.right && node.left != node.right
      modifies node, node.right
      ensures root == old(node.right)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      decreases node, lower, upper
    {
      var pivot: DocNode := node.right;
      ghost var nodeScore := node.score;
      ghost var pivotScore := pivot.score;
      assert TreeStructure(pivot, Bounded(node.score), upper);
      assert TreeStructure(pivot.left, Bounded(node.score), Bounded(pivot.score));
      assert TreeStructure(pivot.right, Bounded(pivot.score), upper);
      assert TreeStructure(node.left, lower, Bounded(node.score));
      var middle := pivot.left;
      var oldLeft := node.left;
      var oldRight := pivot.right;
      assert pivot in pivot.localOwned && pivot.ids in pivot.localOwned;
      assert node.localOwned * Owned(pivot) == {};
      assert pivot.localOwned * Owned(middle) == {};
      assert pivot in Owned(pivot);
      assert Owned(pivot) * Owned(oldLeft) == {};
      DisjointSetExcludes(Owned(pivot), Owned(oldLeft), pivot);
      assert node !in Owned(oldLeft) && pivot !in Owned(oldLeft);
      node.right := middle;
      pivot.left := node;
      assert node.right == middle && node.left == oldLeft && pivot.right == oldRight;
      assert TreeStructure(middle, Bounded(node.score), Bounded(pivot.score));
      assert TreeStructure(oldLeft, lower, Bounded(node.score));
      assert TreeStructure(oldRight, Bounded(pivot.score), upper);
      this.Pull(node);
      node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      assert node.owned == node.localOwned + Owned(oldLeft) + Owned(middle);
      assert pivot.localOwned * node.localOwned == {};
      assert pivot.localOwned * Owned(oldLeft) == {};
      assert pivot.localOwned * Owned(middle) == {};
      assert pivot.localOwned * node.owned == {};
      DisjointSetExcludes(pivot.localOwned, node.owned, pivot);
      DisjointSetExcludes(pivot.localOwned, node.owned, pivot.ids);
      assert node in node.owned && node.ids in node.owned;
      assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
      assert node !in Owned(node.left) && node.ids !in Owned(node.left);
      assert node !in Owned(node.right) && node.ids !in Owned(node.right);
      assert node.localOwned * Owned(node.left) == {};
      assert node.localOwned * Owned(node.right) == {};
      assert Owned(node.left) * Owned(node.right) == {};
      assert node.score == nodeScore && pivot.score == pivotScore;
      assert AboveLower(nodeScore, lower) && BelowUpper(nodeScore, Bounded(pivotScore));
      assert TreeStructure(node.left, lower, Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), Bounded(pivotScore));
      assert TreeStructure(node, lower, Bounded(pivot.score));
      this.Pull(pivot);
      pivot.owned := pivot.localOwned + Owned(pivot.left) + Owned(pivot.right);
      assert pivot in pivot.owned && pivot.ids in pivot.owned;
      assert Owned(pivot.left) <= pivot.owned && Owned(pivot.right) <= pivot.owned;
      assert pivot !in Owned(pivot.left) && pivot.ids !in Owned(pivot.left);
      assert pivot !in Owned(pivot.right) && pivot.ids !in Owned(pivot.right);
      assert pivot.localOwned * Owned(pivot.left) == {};
      assert pivot.localOwned * Owned(pivot.right) == {};
      assert Owned(pivot.left) * Owned(pivot.right) == {};
      assert pivot.score == pivotScore;
      assert AboveLower(pivotScore, lower) && BelowUpper(pivotScore, upper);
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), upper);
      root := pivot;
      assert TreeStructure(root, lower, upper);
      assert TreeSizes(root, lower, upper);
    }

    method {:isolate_assertions} InsertAt(node: DocNode?, score: int, id: int, priority: int, lower: ScoreLimit, upper: ScoreLimit)
        returns (result: DocNode)
      requires TreeShape(node, lower, upper)
      requires TreeHeap(node, lower, upper)
      requires AboveLower(score, lower) && BelowUpper(score, upper)
      modifies TreeFootprint(node, lower, upper)
      ensures TreeShape(result, lower, upper)
      ensures TreeHeap(result, lower, upper)
      ensures forall obj: object {:trigger obj in result.created} :: obj in result.created ==> fresh(obj)
      ensures result.owned == old(TreeFootprint(node, lower, upper)) + result.created
      decreases Size(node)
    {
      ghost var initialFootprint := TreeFootprint(node, lower, upper);
      if node == null {
        result := new DocNode(score, id, priority);
        result.created := {result, result.ids};
        assert result.score == score;
        assert AboveLower(result.score, lower) && BelowUpper(result.score, upper);
        assert result.left == null && result.right == null;
        reveal LocalOwnership();
        reveal ViewShape();
        reveal ViewIdsSorted();
        reveal ViewSize();
        assert LocalOwnership(result);
        match result.view
        case {:split false} EmptyView() =>
          assert false;
        case {:split false} ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView) =>
          assert viewScore == result.score;
          assert viewIds == [id];
          assert viewSize == 1;
          assert leftView == EmptyView && rightView == EmptyView;
          assert ViewIdsSorted(viewIds);
          assert viewSize == |viewIds| + ViewSize(leftView) + ViewSize(rightView);
          assert AboveLower(viewScore, lower);
          assert BelowUpper(viewScore, upper);
          assert ViewShape(EmptyView, lower, Bounded(viewScore));
          assert ViewShape(EmptyView, Bounded(viewScore), upper);
          assert ViewShape(ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView), lower, upper);
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert ViewShape(result.view, lower, upper);
          assert result.count == 1;
          assert result.size == 1;
          assert Size(result.left) == 0 && Size(result.right) == 0;
          reveal TreeStructure();
          reveal TreeSizes();
          assert TreeStructure(result, lower, upper);
          assert result.size == result.count + Size(result.left) + Size(result.right);
          assert TreeSizes(result.left, lower, Bounded(result.score));
          assert TreeSizes(result.right, Bounded(result.score), upper);
          assert result.left == null && result.right == null;
          assert TreeSizes(result, lower, upper);
          assert TreeShape(result, lower, upper);
          assert TreeShape(result.left, lower, Bounded(result.score));
          assert TreeShape(result.right, Bounded(result.score), upper);
          assert result.owned == result.created;
      } else {
        result := node;
        if score == node.score {
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          var oldRightNode := node.right;
          TreeShapeChildren(node, lower, upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          node.InsertId(id);
          result.created := node.created;
          assert node.localOwned == oldLocalOwned + result.created;
          assert oldLeftOwned * oldRightOwned == {};
          assert node.owned == node.localOwned + Owned(node.left) + Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.score == old(node.score);
          assert node.priority == old(node.priority);
          assert node in node.localOwned && node.ids in node.localOwned;
          assert node.localOwned <= node.owned;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          assert TreeStructure(oldLeftNode, lower, Bounded(node.score));
          assert TreeStructure(oldRightNode, Bounded(node.score), upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.right != node;
          assert node.left == oldLeftNode && node.right == oldRightNode;
          if oldLeftNode != null {
            assert ViewHeap(oldLeftNode.view);
          }
          if oldRightNode != null {
            assert ViewHeap(oldRightNode.view);
          }
          reveal ViewHeap();
          assert ViewHeap(node.view);
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == oldNodeOwned + result.created;
        } else if score < node.score {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert node.ids !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert TreeShape(node.right, Bounded(node.score), upper);
          var oldRightNode := node.right;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftFootprint := TreeFootprint(node.left, lower, Bounded(node.score));
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          assert oldLeftFootprint == oldLeftOwned;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldLeftOwned && node.ids !in oldLeftOwned;
          if oldRightNode != null {
            assert oldRightNode in oldRightOwned;
            assert oldLeftFootprint == oldLeftOwned;
            assert oldRightOwned * oldLeftFootprint == {};
            DisjointSetExcludes(oldRightOwned, oldLeftFootprint, oldRightNode);
          }
          if oldRightNode != null {
            assert oldRightNode in oldRightOwned;
            assert oldRightNode !in oldLeftFootprint;
          }
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedLeft := this.InsertAt(oldLeftNode, score, id, priority, lower, Bounded(node.score));
          ghost var childCreated := insertedLeft.created;
          assert insertedLeft.owned == oldLeftOwned + childCreated;
          assert node.localOwned == oldLocalOwned;
          assert oldLocalOwned * oldLeftOwned == {};
          assert childCreated * oldLocalOwned == {};
          assert forall obj: object {:trigger obj in oldRightOwned} :: obj in oldRightOwned ==> !fresh(obj);
          assert childCreated * oldRightOwned == {};
          assert insertedLeft.owned * oldRightOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.right == old(node.right);
          assert node.owned == old(node.owned);
          assert node.owned == oldNodeOwned;
          assert TreeShape(insertedLeft, lower, Bounded(node.score));
          reveal ViewHeap();
          assert ViewHeap(insertedLeft.view);
          assert node.right == oldRightNode;
          assert Owned(oldRightNode) == oldRightOwned;
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          if oldRightNode != null {
            reveal ViewHeap();
            assert ViewHeap(oldRightNode.view);
          }
          node.left := insertedLeft;
          node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
          assert Owned(node.left) == insertedLeft.owned;
          assert Owned(node.right) == oldRightOwned;
          assert node.owned == oldLocalOwned + oldLeftOwned + (oldRightOwned + childCreated);
          assert node.owned == oldNodeOwned + childCreated;
          assert node.owned == oldNodeOwned + childCreated;
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.SortedIds() && node.count > 0;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.left.right != node;
          assert node.right != node;
          assert node.left.left != node.left;
          assert node.left.right != node.left;
          assert node.right != node.left;
          reveal ViewHeap();
          if node.left != null {
            assert ViewHeap(node.left.view);
          }
          if node.right != null {
            assert ViewHeap(node.right.view);
          }
          if node.left.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(node.left.view);
            if node.left.right != null {
              assert ViewHeap(node.left.right.view);
            }
            assert node.right == null || ViewHeap(node.right.view);
            result := this.RotateRight(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        } else {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert node.ids !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert TreeShape(node.left, lower, Bounded(node.score));
          var oldLeftNode := node.left;
          ghost var oldNodeOwned := node.owned;
          ghost var oldRightFootprint := TreeFootprint(node.right, Bounded(node.score), upper);
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldRightNode := node.right;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldRightOwned && node.ids !in oldRightOwned;
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedRight := this.InsertAt(oldRightNode, score, id, priority, Bounded(node.score), upper);
          ghost var childCreated := insertedRight.created;
          assert insertedRight.owned == oldRightFootprint + childCreated;
          assert node.localOwned == oldLocalOwned;
          assert oldLocalOwned * oldRightOwned == {};
          assert childCreated * oldLocalOwned == {};
          assert forall obj: object {:trigger obj in oldLeftOwned} :: obj in oldLeftOwned ==> !fresh(obj);
          assert childCreated * oldLeftOwned == {};
          assert insertedRight.owned * oldLeftOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.left == old(node.left);
          assert node.owned == old(node.owned);
          assert node.owned == oldNodeOwned;
          assert TreeShape(insertedRight, Bounded(node.score), upper);
          reveal ViewHeap();
          assert ViewHeap(insertedRight.view);
          assert node.left == oldLeftNode;
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          node.right := insertedRight;
          node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
          assert Owned(node.left) == oldLeftOwned;
          assert Owned(node.right) == insertedRight.owned;
          assert node.owned == oldLocalOwned + oldLeftOwned + (oldRightOwned + childCreated);
          assert node.owned == oldNodeOwned + childCreated;
          assert node.owned == oldNodeOwned + childCreated;
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.SortedIds() && node.count > 0;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.right != node;
          assert node.right.left != node;
          assert node.left != node;
          assert node.right.right != node.right;
          assert node.right.left != node.right;
          assert node.left != node.right;
          reveal ViewHeap();
          if node.left != null {
            assert ViewHeap(node.left.view);
          }
          if node.right != null {
            assert ViewHeap(node.right.view);
          }
          if node.right.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(ViewOf(node.left));
            assert ViewHeap(ViewOf(node.right));
            assert ViewHeap(ViewOf(node.right.left));
            result := this.RotateLeft(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        }
      }
    }

    method {:verify false} Add(score: int, id: int)
      decreases score, id
    {
      var priority := ((score + 1) * 1103515245 + (id + 1) * 12345) % 2147483647;
      this.root := this.InsertAt(this.root, score, id, priority, Unbounded, Unbounded);
    }

    method {:isolate_assertions} Merge(left: DocNode?, right: DocNode?, ghost split: int)
        returns (result: DocNode?)
      requires GlobalInvariant(left) && GlobalInvariant(right)
      requires ViewAllLess(ViewOf(left), split) && ViewAllGreater(ViewOf(right), split)
      requires GlobalFootprint(left) * GlobalFootprint(right) == {}
      modifies GlobalFootprint(left) + GlobalFootprint(right)
      ensures left != null || right != null ==> result != null
      ensures ViewOf(result) == ViewJoin(old(ViewOf(left)), old(ViewOf(right)))
      ensures result == null || result.size == ViewSize(result.view)
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures GlobalInvariant(result)
      ensures GlobalFootprint(result) == old(GlobalFootprint(left) + GlobalFootprint(right))
      ensures old(GlobalSorted(left) && GlobalSorted(right)) ==> GlobalSorted(result)
      ensures forall bound: int {:trigger ViewAllLess(ViewOf(result), bound)} {:trigger old(ViewAllLess(ViewOf(right), bound))} {:trigger old(ViewAllLess(ViewOf(left), bound))} :: old(ViewAllLess(ViewOf(left), bound) && ViewAllLess(ViewOf(right), bound)) ==> ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int {:trigger ViewAllGreater(ViewOf(result), bound)} {:trigger old(ViewAllGreater(ViewOf(right), bound))} {:trigger old(ViewAllGreater(ViewOf(left), bound))} :: old(ViewAllGreater(ViewOf(left), bound) && ViewAllGreater(ViewOf(right), bound)) ==> ViewAllGreater(ViewOf(result), bound)
      decreases Size(left) + Size(right)
    {
      ghost var oldLeftView := ViewOf(left);
      ghost var oldRightView := ViewOf(right);
      ghost var initialFootprint := GlobalFootprint(left) + GlobalFootprint(right);
      ghost var inputsSorted := GlobalSorted(left) && GlobalSorted(right);
      assert ViewBST(oldLeftView) && ViewBST(oldRightView);
      assert ViewHeap(oldLeftView) && ViewHeap(oldRightView);
      ViewJoinPreservesBST(oldLeftView, oldRightView, split);
      ViewJoinPreservesHeap(oldLeftView, oldRightView);
      forall bound: int | ViewAllLess(oldLeftView, bound) && ViewAllLess(oldRightView, bound)
        ensures ViewAllLess(ViewJoin(oldLeftView, oldRightView), bound)
      {
        ViewJoinPreservesAllLess(oldLeftView, oldRightView, bound);
      }
      forall bound: int | ViewAllGreater(oldLeftView, bound) && ViewAllGreater(oldRightView, bound)
        ensures ViewAllGreater(ViewJoin(oldLeftView, oldRightView), bound)
      {
        ViewJoinPreservesAllGreater(oldLeftView, oldRightView, bound);
      }
      if left == null {
        result := right;
        reveal ViewJoin();
        assert result == null || result.view == ViewJoin(oldLeftView, oldRightView);
        GlobalSizeView(result);
        assert result == null || result.size == ViewSize(result.view);
      } else if right == null {
        result := left;
        reveal ViewJoin();
        assert result == null || result.view == ViewJoin(oldLeftView, oldRightView);
        GlobalSizeView(result);
        assert result == null || result.size == ViewSize(result.view);
      } else if left.priority > right.priority {
        GlobalChildren(left);
        GlobalChildrenDisjoint(left);
        if inputsSorted {
          GlobalSortedChildren(left);
        }
        assert left.count <= left.ids.Length;
        assert left in GlobalFootprint(left);
        assert left !in GlobalFootprint(left.right);
        DisjointSetExcludes(GlobalFootprint(left), GlobalFootprint(right), left);
        ViewAllLessChildren(ViewOf(left), split);
        ViewAllGreaterChildren(ViewOf(right), split);
        assert ViewAllLess(ViewOf(left.right), split);
        reveal GlobalSizes();
        assert GlobalFootprint(left.right) * GlobalFootprint(right) == {};
        ghost var oldMiddleView := ViewOf(left.right);
        ghost var oldFarChild := left.left;
        ghost var oldFarView := ViewOf(left.left);
        ghost var oldFarSize := Size(left.left);
        assert GlobalFootprint(left.left) * (GlobalFootprint(left.right) + GlobalFootprint(right)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild.ids);
        }
        GlobalSizeView(left.left);
        left.right := this.Merge(left.right, right, split);
        assert left.right != null;
        assert left.right.view == ViewJoin(oldMiddleView, oldRightView);
        assert left.left == oldFarChild;
        assert ViewOf(left.left) == oldFarView;
        assert Size(left.left) == oldFarSize;
        assert GlobalInvariant(left.left) && GlobalInvariant(left.right);
        left.owned := left.localOwned + Owned(left.left) + Owned(left.right);
        assert left.count <= left.ids.Length;
        this.Pull(left);
        assert left.view == ViewNode(left.score, left.priority, left.ids[..left.count], left.size, ViewOf(left.left), ViewOf(left.right));
        if oldMiddleView != EmptyView {
          assert oldLeftView != EmptyView;
          assert oldRightView != EmptyView;
          match oldLeftView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v100 */, parentLeft, parentRight) =>
            assert parentRight == oldMiddleView;
            reveal ViewOf();
            assert oldMiddleView != EmptyView;
            match oldRightView
            case {:split false} ViewNode(_ /* _v101 */, rightPriority, _ /* _v102 */, _ /* _v103 */, _ /* _v104 */, _ /* _v105 */) =>
              assert parentPriority > rightPriority;
              ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);
        } else {
          assert oldRightView != EmptyView;
          match oldLeftView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v106 */, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldRightView
            case {:split false} ViewNode(_ /* _v107 */, rightPriority, _ /* _v108 */, _ /* _v109 */, _ /* _v110 */, _ /* _v111 */) =>
              assert parentPriority > rightPriority;
              ViewJoinRewireLeftEmpty(parentScore, parentPriority, parentIds, parentLeft, oldRightView);
        }
        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldLeftView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v112 */, parentLeft, parentRight) =>
            ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);
        } else {
          match oldLeftView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v113 */, parentLeft, parentRight) =>
            ViewJoinRewireLeftEmpty(parentScore, parentPriority, parentIds, parentLeft, oldRightView);
        }
        assert left.view == ViewNode(left.score, left.priority, left.ids[..left.count], left.size, ViewOf(left.left), ViewOf(left.right));
        assert ViewOf(left) == ViewJoin(oldLeftView, oldRightView);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal LocalOwnership();
        assert GlobalInvariant(left);
        assert GlobalFootprint(left) == initialFootprint;
        assert inputsSorted ==> GlobalSorted(left);
        result := left;
      } else {
        GlobalChildren(right);
        GlobalChildrenDisjoint(right);
        if inputsSorted {
          GlobalSortedChildren(right);
        }
        assert right.count <= right.ids.Length;
        assert right in GlobalFootprint(right);
        DisjointSetExcludes(GlobalFootprint(right), GlobalFootprint(left), right);
        assert left != null;
        ViewAllLessChildren(ViewOf(left), split);
        ViewAllGreaterChildren(ViewOf(right), split);
        assert ViewAllGreater(ViewOf(right.left), split);
        reveal GlobalSizes();
        assert right !in Owned(left) && right !in Owned(right.left);
        assert GlobalFootprint(left) * GlobalFootprint(right.left) == {};
        ghost var oldMiddleView := ViewOf(right.left);
        ghost var oldFarChild := right.right;
        ghost var oldFarView := ViewOf(right.right);
        ghost var oldFarSize := Size(right.right);
        assert GlobalFootprint(right.right) * (GlobalFootprint(left) + GlobalFootprint(right.left)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild.ids);
        }
        GlobalSizeView(right.right);
        right.left := this.Merge(left, right.left, split);
        assert right.left != null;
        assert right.left.view == ViewJoin(oldLeftView, oldMiddleView);
        assert right.right == oldFarChild;
        assert ViewOf(right.right) == oldFarView;
        assert Size(right.right) == oldFarSize;
        assert GlobalInvariant(right.left) && GlobalInvariant(right.right);
        right.owned := right.localOwned + Owned(right.left) + Owned(right.right);
        assert right.count <= right.ids.Length;
        this.Pull(right);
        assert right.view == ViewNode(right.score, right.priority, right.ids[..right.count], right.size, ViewOf(right.left), ViewOf(right.right));
        if oldMiddleView != EmptyView {
          assert oldLeftView != EmptyView;
          match oldRightView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v114 */, parentLeft, parentRight) =>
            reveal ViewOf();
            assert parentLeft == oldMiddleView;
            assert oldMiddleView != EmptyView;
            match oldLeftView
            case {:split false} ViewNode(_ /* _v115 */, leftPriority, _ /* _v116 */, _ /* _v117 */, _ /* _v118 */, _ /* _v119 */) =>
              assert leftPriority <= parentPriority;
        } else {
          assert oldLeftView != EmptyView;
          match oldRightView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v120 */, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldLeftView
            case {:split false} ViewNode(_ /* _v121 */, leftPriority, _ /* _v122 */, _ /* _v123 */, _ /* _v124 */, _ /* _v125 */) =>
              assert leftPriority <= parentPriority;
        }
        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldRightView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v126 */, parentLeft, parentRight) =>
            ViewJoinRewireRight(parentScore, parentPriority, parentIds, oldLeftView, oldMiddleView, parentRight);
        } else {
          match oldRightView
          case {:split false} ViewNode(parentScore, parentPriority, parentIds, _ /* _v127 */, parentLeft, parentRight) =>
            ViewJoinRewireRightEmpty(parentScore, parentPriority, parentIds, oldLeftView, parentRight);
        }
        assert ViewOf(right) == ViewJoin(oldLeftView, oldRightView);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal LocalOwnership();
        assert GlobalInvariant(right);
        assert GlobalFootprint(right) == initialFootprint;
        assert inputsSorted ==> GlobalSorted(right);
        result := right;
      }
    }

    method {:isolate_assertions} RemoveAt(node: DocNode?, score: int, id: int)
        returns (result: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      modifies GlobalFootprint(node)
      ensures GlobalInvariant(result) && GlobalSorted(result)
      ensures GlobalFootprint(result) <= old(GlobalFootprint(node))
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures result == null || result.size == ViewSize(result.view)
      ensures node != null ==> ViewRootAtMost(ViewOf(result), old(node.priority))
      ensures forall bound: int {:trigger ViewAllLess(ViewOf(result), bound)} {:trigger old(ViewAllLess(ViewOf(node), bound))} :: old(ViewAllLess(ViewOf(node), bound)) ==> ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int {:trigger ViewAllGreater(ViewOf(result), bound)} {:trigger old(ViewAllGreater(ViewOf(node), bound))} :: old(ViewAllGreater(ViewOf(node), bound)) ==> ViewAllGreater(ViewOf(result), bound)
      decreases Size(node)
    {
      if node == null {
        result := null;
        return;
      }
      ghost var initialView := ViewOf(node);
      ghost var initialFootprint := GlobalFootprint(node);
      ghost var initialLocalOwned := node.localOwned;
      ghost var initialLeftOwned := Owned(node.left);
      ghost var initialRightOwned := Owned(node.right);
      GlobalChildren(node);
      GlobalSortedChildren(node);
      GlobalChildrenDisjoint(node);
      ViewBSTNodeChildren(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
      if score < node.score {
        ghost var oldChildView := ViewOf(node.left);
        ghost var farChild := node.right;
        ghost var farFootprint := GlobalFootprint(farChild);
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert node !in GlobalFootprint(node.left);
        assert GlobalFootprint(farChild) * GlobalFootprint(node.left) == {};
        if farChild != null {
          assert farChild in GlobalFootprint(farChild) && farChild.ids in GlobalFootprint(farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.left), farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.left), farChild.ids);
        }
        assert ViewAllLess(oldChildView, node.score);
        node.left := this.RemoveAt(node.left, score, id);
        assert node.right == farChild;
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert ViewAllLess(ViewOf(node.left), node.score);
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
        forall bound: int | ViewAllLess(initialView, bound)
          ensures ViewAllLess(ViewOf(node.left), bound)
        {
          ViewAllLessChildren(initialView, bound);
          assert ViewAllLess(oldChildView, bound);
        }
        node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      } else if score > node.score {
        ghost var oldChildView := ViewOf(node.right);
        ghost var farChild := node.left;
        ghost var farFootprint := GlobalFootprint(farChild);
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert node !in GlobalFootprint(node.right);
        assert GlobalFootprint(farChild) * GlobalFootprint(node.right) == {};
        if farChild != null {
          assert farChild in GlobalFootprint(farChild) && farChild.ids in GlobalFootprint(farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.right), farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.right), farChild.ids);
        }
        assert ViewAllGreater(oldChildView, node.score);
        node.right := this.RemoveAt(node.right, score, id);
        assert node.left == farChild;
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert ViewAllGreater(ViewOf(node.right), node.score);
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
        forall bound: int | ViewAllLess(initialView, bound)
          ensures ViewAllLess(ViewOf(node.right), bound)
        {
          ViewAllLessChildren(initialView, bound);
          assert ViewAllLess(oldChildView, bound);
        }
        node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      } else {
        node.RemoveId(id);
        if node.count == 0 {
          result := this.Merge(node.left, node.right, node.score);
          return;
        }
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
      }
      assert node.localOwned == initialLocalOwned;
      assert Owned(node.left) <= initialLeftOwned;
      assert Owned(node.right) <= initialRightOwned;
      assert node !in Owned(node.left) && node !in Owned(node.right);
      assert node.left != node && node.right != node;
      ghost var beforePullLeft := ViewOf(node.left);
      ghost var beforePullRight := ViewOf(node.right);
      assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
      GlobalSizeView(node.left);
      GlobalSizeView(node.right);
      assert ViewAllLess(ViewOf(node.left), node.score);
      assert ViewAllGreater(ViewOf(node.right), node.score);
      assert node.SortedIds();
      assert GlobalSorted(node.left) && GlobalSorted(node.right);
      this.Pull(node);
      assert ViewOf(node.left) == beforePullLeft && ViewOf(node.right) == beforePullRight;
      assert node.owned <= initialFootprint;
      assert LocalOwnership(node);
      assert GlobalStructure(node.left) && GlobalStructure(node.right);
      assert ViewBST(ViewOf(node.left)) && ViewBST(ViewOf(node.right));
      assert ViewAllLess(ViewOf(node.left), node.score);
      assert ViewAllGreater(ViewOf(node.right), node.score);
      assert ViewBST(node.view);
      forall bound: int | ViewAllLess(initialView, bound)
        ensures ViewAllLess(ViewOf(node), bound)
      {
        ViewAllLessChildren(initialView, bound);
        reveal ViewAllLess();
        assert ViewAllLess(ViewOf(node.left), bound);
        assert ViewAllLess(ViewOf(node.right), bound);
      }
      assert GlobalStructure(node);
      assert GlobalSizes(node);
      assert GlobalHeap(node);
      assert GlobalSorted(node);
      result := node;
    }

    method {:verify false} Remove(score: int, id: int)
      decreases score, id
    {
      this.root := this.RemoveAt(this.root, score, id);
    }

    method {:verify false} Rank(score: int, hasId: bool, id: int)
        returns (rank: nat)
      decreases score, hasId, id
    {
      var node := this.root;
      rank := 0;
      while node != null {
        if score < node.score {
          node := node.left;
        } else if score > node.score {
          rank := rank + Size(node.left) + node.count;
          node := node.right;
        } else {
          rank := rank + Size(node.left);
          if hasId {
            var position := node.LowerBound(id);
            rank := rank + position;
          }
          return;
        }
      }
    }

    method {:verify false} CountAtMost(score: int) returns (count: nat)
      decreases score
    {
      var node := this.root;
      count := 0;
      while node != null {
        if score < node.score {
          node := node.left;
        } else {
          count := count + Size(node.left) + node.count;
          node := node.right;
        }
      }
    }

    method {:verify false} CollectInto(node: DocNode?, minScore: int, maxScore: int, output: array<int>, used: nat)
        returns (next: nat)
      decreases node, minScore, maxScore, output, used
    {
      next := used;
      if node == null || next == output.Length {
        return;
      }
      if minScore < node.score {
        next := this.CollectInto(node.left, minScore, maxScore, output, next);
      }
      if minScore <= node.score <= maxScore {
        var index := 0;
        while index < node.count && next < output.Length
          decreases node.count - index, if index < node.count then output.Length - next else 0 - 1
        {
          output[next] := node.ids[index];
          next := next + 1;
          index := index + 1;
        }
      }
      if node.score < maxScore && next < output.Length {
        next := this.CollectInto(node.right, minScore, maxScore, output, next);
      }
    }

    method {:verify false} CollectRange(minScore: int, maxScore: int, limit: nat)
        returns (ids: seq<int>)
      decreases minScore, maxScore, limit
    {
      var output := new int[limit];
      var used := this.CollectInto(this.root, minScore, maxScore, output, 0);
      ids := output[..used];
    }

    method {:verify false} GetAtRank(rank: nat)
        returns (found: bool, score: int, id: int)
      decreases rank
    {
      var node := this.root;
      var remaining := rank;
      found, score, id := false, 0, 0;
      while node != null {
        var leftSize := Size(node.left);
        if remaining < leftSize {
          node := node.left;
        } else if remaining < leftSize + node.count {
          found, score, id := true, node.score, node.ids[remaining - leftSize];
          return;
        } else {
          remaining := remaining - leftSize - node.count;
          node := node.right;
        }
      }
    }
  }
}
")]

//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

// When --include-runtime is true, this file is directly prepended
// to the output program. We have to avoid these using directives in that case
// since they can only appear before any other declarations.
// The DafnyRuntime.csproj file is the only place that ISDAFNYRUNTIMELIB is defined,
// so these are only active when building the C# DafnyRuntime.dll library.
#if ISDAFNYRUNTIMELIB
using System; // for Func
using System.Numerics;
using System.Collections;
#endif

namespace DafnyAssembly {
  [AttributeUsage(AttributeTargets.Assembly)]
  public class DafnySourceAttribute : Attribute {
    public readonly string dafnySourceText;
    public DafnySourceAttribute(string txt) { dafnySourceText = txt; }
  }
}

namespace Dafny {
  using System.Collections.Generic;
  using System.Collections.Immutable;
  using System.Linq;

  // Similar to System.Text.Rune, which would be perfect to use
  // except that it isn't available in the platforms we support
  // (.NET Standard 2.0 and .NET Framework 4.5.2)
  public readonly struct Rune : IComparable, IComparable<Rune>, IEquatable<Rune> {

    private readonly uint _value;

    public Rune(int value)
      : this((uint)value) {
    }

    public Rune(uint value) {
      if (!(value < 0xD800 || (0xE000 <= value && value < 0x11_0000))) {
        throw new ArgumentException();
      }

      _value = value;
    }

    public static bool IsRune(BigInteger i) {
      return (0 <= i && i < 0xD800) || (0xE000 <= i && i < 0x11_0000);
    }

    public int Value => (int)_value;

    public bool Equals(Rune other) => this == other;

    public override bool Equals(object obj) => (obj is Rune other) && Equals(other);

    public override int GetHashCode() => Value;

    // Values are always between 0 and 0x11_0000, so overflow isn't possible
    public int CompareTo(Rune other) => this.Value - other.Value;

    int IComparable.CompareTo(object obj) {
      switch (obj) {
        case null:
          return 1; // non-null ("this") always sorts after null
        case Rune other:
          return CompareTo(other);
        default:
          throw new ArgumentException();
      }
    }

    public static bool operator ==(Rune left, Rune right) => left._value == right._value;

    public static bool operator !=(Rune left, Rune right) => left._value != right._value;

    public static bool operator <(Rune left, Rune right) => left._value < right._value;

    public static bool operator <=(Rune left, Rune right) => left._value <= right._value;

    public static bool operator >(Rune left, Rune right) => left._value > right._value;

    public static bool operator >=(Rune left, Rune right) => left._value >= right._value;

    public static explicit operator Rune(int value) => new Rune(value);
    public static explicit operator Rune(BigInteger value) => new Rune((uint)value);

    // Defined this way to be consistent with System.Text.Rune,
    // but note that Dafny will use Helpers.ToString(rune),
    // which will print in the style of a character literal instead.
    public override string ToString() {
      return char.ConvertFromUtf32(Value);
    }

    // Replacement for String.EnumerateRunes() from newer platforms
    public static IEnumerable<Rune> Enumerate(string s) {
      var sLength = s.Length;
      for (var i = 0; i < sLength; i++) {
        if (char.IsHighSurrogate(s[i])) {
          if (char.IsLowSurrogate(s[i + 1])) {
            yield return (Rune)char.ConvertToUtf32(s[i], s[i + 1]);
            i++;
          } else {
            throw new ArgumentException();
          }
        } else if (char.IsLowSurrogate(s[i])) {
          throw new ArgumentException();
        } else {
          yield return (Rune)s[i];
        }
      }
    }
  }

  public interface ISet<out T> {
    int Count { get; }
    long LongCount { get; }
    IEnumerable<T> Elements { get; }
    IEnumerable<ISet<T>> AllSubsets { get; }
    bool Contains<G>(G t);
    bool EqualsAux(ISet<object> other);
    ISet<U> DowncastClone<U>(Func<T, U> converter);
  }

  public class Set<T> : ISet<T> {
    readonly ImmutableHashSet<T> setImpl;
    readonly bool containsNull;
    Set(ImmutableHashSet<T> d, bool containsNull) {
      this.setImpl = d;
      this.containsNull = containsNull;
    }

    public static readonly ISet<T> Empty = new Set<T>(ImmutableHashSet<T>.Empty, false);

    private static readonly TypeDescriptor<ISet<T>> _TYPE = new Dafny.TypeDescriptor<ISet<T>>(Empty);
    public static TypeDescriptor<ISet<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static ISet<T> FromElements(params T[] values) {
      return FromCollection(values);
    }

    public static Set<T> FromISet(ISet<T> s) {
      return s as Set<T> ?? FromCollection(s.Elements);
    }

    public static Set<T> FromCollection(IEnumerable<T> values) {
      var d = ImmutableHashSet<T>.Empty.ToBuilder();
      var containsNull = false;
      foreach (T t in values) {
        if (t == null) {
          containsNull = true;
        } else {
          d.Add(t);
        }
      }

      return new Set<T>(d.ToImmutable(), containsNull);
    }

    public static ISet<T> FromCollectionPlusOne(IEnumerable<T> values, T oneMoreValue) {
      var d = ImmutableHashSet<T>.Empty.ToBuilder();
      var containsNull = false;
      if (oneMoreValue == null) {
        containsNull = true;
      } else {
        d.Add(oneMoreValue);
      }

      foreach (T t in values) {
        if (t == null) {
          containsNull = true;
        } else {
          d.Add(t);
        }
      }

      return new Set<T>(d.ToImmutable(), containsNull);
    }

    public ISet<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is ISet<U> th) {
        return th;
      } else {
        var d = ImmutableHashSet<U>.Empty.ToBuilder();
        foreach (var t in this.setImpl) {
          var u = converter(t);
          d.Add(u);
        }

        return new Set<U>(d.ToImmutable(), this.containsNull);
      }
    }

    public int Count {
      get { return this.setImpl.Count + (containsNull ? 1 : 0); }
    }

    public long LongCount {
      get { return this.setImpl.Count + (containsNull ? 1 : 0); }
    }

    public IEnumerable<T> Elements {
      get {
        if (containsNull) {
          yield return default(T);
        }

        foreach (var t in this.setImpl) {
          yield return t;
        }
      }
    }

    /// <summary>
    /// This is an inefficient iterator for producing all subsets of "this".
    /// </summary>
    public IEnumerable<ISet<T>> AllSubsets {
      get {
        // Start by putting all set elements into a list, but don't include null
        var elmts = new List<T>();
        elmts.AddRange(this.setImpl);
        var n = elmts.Count;
        var which = new bool[n];
        var s = ImmutableHashSet<T>.Empty.ToBuilder();
        while (true) {
          // yield both the subset without null and, if null is in the original set, the subset with null included
          var ihs = s.ToImmutable();
          yield return new Set<T>(ihs, false);
          if (containsNull) {
            yield return new Set<T>(ihs, true);
          }

          // "add 1" to "which", as if doing a carry chain.  For every digit changed, change the membership of the corresponding element in "s".
          int i = 0;
          for (; i < n && which[i]; i++) {
            which[i] = false;
            s.Remove(elmts[i]);
          }

          if (i == n) {
            // we have cycled through all the subsets
            break;
          }

          which[i] = true;
          s.Add(elmts[i]);
        }
      }
    }

    public bool Equals(ISet<T> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }

      if (other == null || Count != other.Count) {
        return false;
      }

      foreach (var elmt in Elements) {
        if (!other.Contains(elmt)) {
          return false;
        }
      }

      return true;
    }

    public override bool Equals(object other) {
      if (other is ISet<T>) {
        return Equals((ISet<T>)other);
      }

      var th = this as ISet<object>;
      var oth = other as ISet<object>;
      if (th != null && oth != null) {
        // We'd like to obtain the more specific type parameter U for oth's type ISet<U>.
        // We do that by making a dynamically dispatched call, like:
        //     oth.Equals(this)
        // The hope is then that its comparison "this is ISet<U>" (that is, the first "if" test
        // above, but in the call "oth.Equals(this)") will be true and the non-virtual Equals
        // can be called. However, such a recursive call to "oth.Equals(this)" could turn
        // into infinite recursion. Therefore, we instead call "oth.EqualsAux(this)", which
        // performs the desired type test, but doesn't recurse any further.
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }

    public bool EqualsAux(ISet<object> other) {
      var s = other as ISet<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (containsNull) {
        hashCode = hashCode * (Dafny.Helpers.GetHashCode(default(T)) + 3);
      }

      foreach (var t in this.setImpl) {
        hashCode = hashCode * (Dafny.Helpers.GetHashCode(t) + 3);
      }

      return hashCode;
    }

    public override string ToString() {
      var s = "{";
      var sep = "";
      if (containsNull) {
        s += sep + Dafny.Helpers.ToString(default(T));
        sep = ", ";
      }

      foreach (var t in this.setImpl) {
        s += sep + Dafny.Helpers.ToString(t);
        sep = ", ";
      }

      return s + "}";
    }
    public static bool IsProperSubsetOf(ISet<T> th, ISet<T> other) {
      return th.Count < other.Count && IsSubsetOf(th, other);
    }
    public static bool IsSubsetOf(ISet<T> th, ISet<T> other) {
      if (other.Count < th.Count) {
        return false;
      }
      foreach (T t in th.Elements) {
        if (!other.Contains(t)) {
          return false;
        }
      }
      return true;
    }
    public static bool IsDisjointFrom(ISet<T> th, ISet<T> other) {
      ISet<T> a, b;
      if (th.Count < other.Count) {
        a = th; b = other;
      } else {
        a = other; b = th;
      }
      foreach (T t in a.Elements) {
        if (b.Contains(t)) {
          return false;
        }
      }
      return true;
    }
    public bool Contains<G>(G t) {
      return t == null ? containsNull : t is T && this.setImpl.Contains((T)(object)t);
    }
    public static ISet<T> Union(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Union(b.setImpl), a.containsNull || b.containsNull);
    }
    public static ISet<T> Intersect(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Intersect(b.setImpl), a.containsNull && b.containsNull);
    }
    public static ISet<T> Difference(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Except(b.setImpl), a.containsNull && !b.containsNull);
    }
  }

  public interface IMultiSet<out T> {
    bool IsEmpty { get; }
    int Count { get; }
    long LongCount { get; }
    BigInteger ElementCount { get; }
    IEnumerable<T> Elements { get; }
    IEnumerable<T> UniqueElements { get; }
    bool Contains<G>(G t);
    BigInteger Select<G>(G t);
    IMultiSet<T> Update<G>(G t, BigInteger i);
    bool EqualsAux(IMultiSet<object> other);
    IMultiSet<U> DowncastClone<U>(Func<T, U> converter);
  }

  public class MultiSet<T> : IMultiSet<T> {
    readonly ImmutableDictionary<T, BigInteger> dict;
    readonly BigInteger occurrencesOfNull;  // stupidly, a Dictionary in .NET cannot use "null" as a key
    MultiSet(ImmutableDictionary<T, BigInteger>.Builder d, BigInteger occurrencesOfNull) {
      dict = d.ToImmutable();
      this.occurrencesOfNull = occurrencesOfNull;
    }
    public static readonly MultiSet<T> Empty = new MultiSet<T>(ImmutableDictionary<T, BigInteger>.Empty.ToBuilder(), BigInteger.Zero);

    private static readonly TypeDescriptor<IMultiSet<T>> _TYPE = new Dafny.TypeDescriptor<IMultiSet<T>>(Empty);
    public static TypeDescriptor<IMultiSet<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static MultiSet<T> FromIMultiSet(IMultiSet<T> s) {
      return s as MultiSet<T> ?? FromCollection(s.Elements);
    }
    public static MultiSet<T> FromElements(params T[] values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (T t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t, out var i)) {
            i = BigInteger.Zero;
          }
          d[t] = i + 1;
        }
      }
      return new MultiSet<T>(d, occurrencesOfNull);
    }

    public static MultiSet<T> FromCollection(IEnumerable<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (T t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t,
                out var i)) {
            i = BigInteger.Zero;
          }

          d[t] = i + 1;
        }
      }

      return new MultiSet<T>(d,
        occurrencesOfNull);
    }

    public static MultiSet<T> FromSeq(ISequence<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (var t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t,
                out var i)) {
            i = BigInteger.Zero;
          }

          d[t] = i + 1;
        }
      }

      return new MultiSet<T>(d,
        occurrencesOfNull);
    }
    public static MultiSet<T> FromSet(ISet<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var containsNull = false;
      foreach (T t in values.Elements) {
        if (t == null) {
          containsNull = true;
        } else {
          d[t] = BigInteger.One;
        }
      }
      return new MultiSet<T>(d, containsNull ? BigInteger.One : BigInteger.Zero);
    }
    public IMultiSet<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is IMultiSet<U> th) {
        return th;
      } else {
        var d = ImmutableDictionary<U, BigInteger>.Empty.ToBuilder();
        foreach (var item in this.dict) {
          var k = converter(item.Key);
          d.Add(k, item.Value);
        }
        return new MultiSet<U>(d, this.occurrencesOfNull);
      }
    }

    public bool Equals(IMultiSet<T> other) {
      return IsSubsetOf(this, other) && IsSubsetOf(other, this);
    }
    public override bool Equals(object other) {
      if (other is IMultiSet<T>) {
        return Equals((IMultiSet<T>)other);
      }
      var th = this as IMultiSet<object>;
      var oth = other as IMultiSet<object>;
      if (th != null && oth != null) {
        // See comment in Set.Equals
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }

    public bool EqualsAux(IMultiSet<object> other) {
      var s = other as IMultiSet<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (occurrencesOfNull > 0) {
        var key = Dafny.Helpers.GetHashCode(default(T));
        key = (key << 3) | (key >> 29) ^ occurrencesOfNull.GetHashCode();
        hashCode = hashCode * (key + 3);
      }
      foreach (var kv in dict) {
        var key = Dafny.Helpers.GetHashCode(kv.Key);
        key = (key << 3) | (key >> 29) ^ kv.Value.GetHashCode();
        hashCode = hashCode * (key + 3);
      }
      return hashCode;
    }
    public override string ToString() {
      var s = "multiset{";
      var sep = "";
      for (var i = BigInteger.Zero; i < occurrencesOfNull; i++) {
        s += sep + Dafny.Helpers.ToString(default(T));
        sep = ", ";
      }
      foreach (var kv in dict) {
        var t = Dafny.Helpers.ToString(kv.Key);
        for (var i = BigInteger.Zero; i < kv.Value; i++) {
          s += sep + t;
          sep = ", ";
        }
      }
      return s + "}";
    }
    public static bool IsProperSubsetOf(IMultiSet<T> th, IMultiSet<T> other) {
      // Be sure to use ElementCount to avoid casting into 32 bits
      // integers that could lead to overflows (see https://github.com/dafny-lang/dafny/issues/5554)
      return th.ElementCount < other.ElementCount && IsSubsetOf(th, other);
    }
    public static bool IsSubsetOf(IMultiSet<T> th, IMultiSet<T> other) {
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      if (b.occurrencesOfNull < a.occurrencesOfNull) {
        return false;
      }
      foreach (T t in a.dict.Keys) {
        if (b.dict.ContainsKey(t)) {
          if (b.dict[t] < a.dict[t]) {
            return false;
          }
        } else {
          if (a.dict[t] != BigInteger.Zero) {
            return false;
          }
        }
      }
      return true;
    }
    public static bool IsDisjointFrom(IMultiSet<T> th, IMultiSet<T> other) {
      foreach (T t in th.UniqueElements) {
        if (other.Contains(t)) {
          return false;
        }
      }
      return true;
    }

    public bool Contains<G>(G t) {
      return Select(t) != 0;
    }
    public BigInteger Select<G>(G t) {
      if (t == null) {
        return occurrencesOfNull;
      }

      if (t is T && dict.TryGetValue((T)(object)t, out var m)) {
        return m;
      } else {
        return BigInteger.Zero;
      }
    }
    public IMultiSet<T> Update<G>(G t, BigInteger i) {
      if (Select(t) == i) {
        return this;
      } else if (t == null) {
        var r = dict.ToBuilder();
        return new MultiSet<T>(r, i);
      } else {
        var r = dict.ToBuilder();
        r[(T)(object)t] = i;
        return new MultiSet<T>(r, occurrencesOfNull);
      }
    }
    public static IMultiSet<T> Union(IMultiSet<T> th, IMultiSet<T> other) {
      if (th.IsEmpty) {
        return other;
      } else if (other.IsEmpty) {
        return th;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (!r.TryGetValue(t, out var i)) {
          i = BigInteger.Zero;
        }
        r[t] = i + a.dict[t];
      }
      foreach (T t in b.dict.Keys) {
        if (!r.TryGetValue(t, out var i)) {
          i = BigInteger.Zero;
        }
        r[t] = i + b.dict[t];
      }
      return new MultiSet<T>(r, a.occurrencesOfNull + b.occurrencesOfNull);
    }
    public static IMultiSet<T> Intersect(IMultiSet<T> th, IMultiSet<T> other) {
      if (th.IsEmpty) {
        return th;
      } else if (other.IsEmpty) {
        return other;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (b.dict.ContainsKey(t)) {
          r.Add(t, a.dict[t] < b.dict[t] ? a.dict[t] : b.dict[t]);
        }
      }
      return new MultiSet<T>(r, a.occurrencesOfNull < b.occurrencesOfNull ? a.occurrencesOfNull : b.occurrencesOfNull);
    }
    public static IMultiSet<T> Difference(IMultiSet<T> th, IMultiSet<T> other) { // \result == this - other
      if (other.IsEmpty) {
        return th;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (!b.dict.ContainsKey(t)) {
          r.Add(t, a.dict[t]);
        } else if (b.dict[t] < a.dict[t]) {
          r.Add(t, a.dict[t] - b.dict[t]);
        }
      }
      return new MultiSet<T>(r, b.occurrencesOfNull < a.occurrencesOfNull ? a.occurrencesOfNull - b.occurrencesOfNull : BigInteger.Zero);
    }

    public bool IsEmpty { get { return occurrencesOfNull == 0 && dict.IsEmpty; } }

    public int Count {
      get { return (int)ElementCount; }
    }
    public long LongCount {
      get { return (long)ElementCount; }
    }

    public BigInteger ElementCount {
      get {
        // This is inefficient
        var c = occurrencesOfNull;
        foreach (var item in dict) {
          c += item.Value;
        }
        return c;
      }
    }

    public IEnumerable<T> Elements {
      get {
        for (var i = BigInteger.Zero; i < occurrencesOfNull; i++) {
          yield return default(T);
        }
        foreach (var item in dict) {
          for (var i = BigInteger.Zero; i < item.Value; i++) {
            yield return item.Key;
          }
        }
      }
    }

    public IEnumerable<T> UniqueElements {
      get {
        if (!occurrencesOfNull.IsZero) {
          yield return default(T);
        }
        foreach (var key in dict.Keys) {
          if (dict[key] != 0) {
            yield return key;
          }
        }
      }
    }
  }

  public interface IMap<out U, out V> {
    int Count { get; }
    long LongCount { get; }
    ISet<U> Keys { get; }
    ISet<V> Values { get; }
    IEnumerable<IPair<U, V>> ItemEnumerable { get; }
    bool Contains<G>(G t);
    /// <summary>
    /// Returns "true" iff "this is IMap<object, object>" and "this" equals "other".
    /// </summary>
    bool EqualsObjObj(IMap<object, object> other);
    IMap<UU, VV> DowncastClone<UU, VV>(Func<U, UU> keyConverter, Func<V, VV> valueConverter);
  }

  public class Map<U, V> : IMap<U, V> {
    readonly ImmutableDictionary<U, V> dict;
    readonly bool hasNullKey;  // true when "null" is a key of the Map
    readonly V nullValue;  // if "hasNullKey", the value that "null" maps to

    private Map(ImmutableDictionary<U, V>.Builder d, bool hasNullKey, V nullValue) {
      dict = d.ToImmutable();
      this.hasNullKey = hasNullKey;
      this.nullValue = nullValue;
    }
    public static readonly Map<U, V> Empty = new Map<U, V>(ImmutableDictionary<U, V>.Empty.ToBuilder(), false, default(V));

    private Map(ImmutableDictionary<U, V> d, bool hasNullKey, V nullValue) {
      dict = d;
      this.hasNullKey = hasNullKey;
      this.nullValue = nullValue;
    }

    private static readonly TypeDescriptor<IMap<U, V>> _TYPE = new Dafny.TypeDescriptor<IMap<U, V>>(Empty);
    public static TypeDescriptor<IMap<U, V>> _TypeDescriptor() {
      return _TYPE;
    }

    public static Map<U, V> FromElements(params IPair<U, V>[] values) {
      var d = ImmutableDictionary<U, V>.Empty.ToBuilder();
      var hasNullKey = false;
      var nullValue = default(V);
      foreach (var p in values) {
        if (p.Car == null) {
          hasNullKey = true;
          nullValue = p.Cdr;
        } else {
          d[p.Car] = p.Cdr;
        }
      }
      return new Map<U, V>(d, hasNullKey, nullValue);
    }
    public static Map<U, V> FromCollection(IEnumerable<IPair<U, V>> values) {
      var d = ImmutableDictionary<U, V>.Empty.ToBuilder();
      var hasNullKey = false;
      var nullValue = default(V);
      foreach (var p in values) {
        if (p.Car == null) {
          hasNullKey = true;
          nullValue = p.Cdr;
        } else {
          d[p.Car] = p.Cdr;
        }
      }
      return new Map<U, V>(d, hasNullKey, nullValue);
    }
    public static Map<U, V> FromIMap(IMap<U, V> m) {
      return m as Map<U, V> ?? FromCollection(m.ItemEnumerable);
    }
    public IMap<UU, VV> DowncastClone<UU, VV>(Func<U, UU> keyConverter, Func<V, VV> valueConverter) {
      if (this is IMap<UU, VV> th) {
        return th;
      } else {
        var d = ImmutableDictionary<UU, VV>.Empty.ToBuilder();
        foreach (var item in this.dict) {
          var k = keyConverter(item.Key);
          var v = valueConverter(item.Value);
          d.Add(k, v);
        }
        return new Map<UU, VV>(d, this.hasNullKey, (VV)(object)this.nullValue);
      }
    }
    public int Count {
      get { return dict.Count + (hasNullKey ? 1 : 0); }
    }
    public long LongCount {
      get { return dict.Count + (hasNullKey ? 1 : 0); }
    }

    public bool Equals(IMap<U, V> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }

      if (other == null || LongCount != other.LongCount) {
        return false;
      }

      if (hasNullKey) {
        if (!other.Contains(default(U)) || !object.Equals(nullValue, Select(other, default(U)))) {
          return false;
        }
      }

      foreach (var item in dict) {
        if (!other.Contains(item.Key) || !object.Equals(item.Value, Select(other, item.Key))) {
          return false;
        }
      }
      return true;
    }
    public bool EqualsObjObj(IMap<object, object> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }
      if (!(this is IMap<object, object>) || other == null || LongCount != other.LongCount) {
        return false;
      }
      var oth = Map<object, object>.FromIMap(other);
      if (hasNullKey) {
        if (!oth.Contains(default(U)) || !object.Equals(nullValue, Map<object, object>.Select(oth, default(U)))) {
          return false;
        }
      }
      foreach (var item in dict) {
        if (!other.Contains(item.Key) || !object.Equals(item.Value, Map<object, object>.Select(oth, item.Key))) {
          return false;
        }
      }
      return true;
    }
    public override bool Equals(object other) {
      // See comment in Set.Equals
      var m = other as IMap<U, V>;
      if (m != null) {
        return Equals(m);
      }
      var imapoo = other as IMap<object, object>;
      if (imapoo != null) {
        return EqualsObjObj(imapoo);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (hasNullKey) {
        var key = Dafny.Helpers.GetHashCode(default(U));
        key = (key << 3) | (key >> 29) ^ Dafny.Helpers.GetHashCode(nullValue);
        hashCode = hashCode * (key + 3);
      }
      foreach (var kv in dict) {
        var key = Dafny.Helpers.GetHashCode(kv.Key);
        key = (key << 3) | (key >> 29) ^ Dafny.Helpers.GetHashCode(kv.Value);
        hashCode = hashCode * (key + 3);
      }
      return hashCode;
    }
    public override string ToString() {
      var s = "map[";
      var sep = "";
      if (hasNullKey) {
        s += sep + Dafny.Helpers.ToString(default(U)) + " := " + Dafny.Helpers.ToString(nullValue);
        sep = ", ";
      }
      foreach (var kv in dict) {
        s += sep + Dafny.Helpers.ToString(kv.Key) + " := " + Dafny.Helpers.ToString(kv.Value);
        sep = ", ";
      }
      return s + "]";
    }
    public bool Contains<G>(G u) {
      return u == null ? hasNullKey : u is U && dict.ContainsKey((U)(object)u);
    }
    public static V Select(IMap<U, V> th, U index) {
      // the following will throw an exception if "index" in not a key of the map
      var m = FromIMap(th);
      return index == null && m.hasNullKey ? m.nullValue : m.dict[index];
    }
    public static IMap<U, V> Update(IMap<U, V> th, U index, V val) {
      var m = FromIMap(th);
      var d = m.dict.ToBuilder();
      if (index == null) {
        return new Map<U, V>(d, true, val);
      } else {
        d[index] = val;
        return new Map<U, V>(d, m.hasNullKey, m.nullValue);
      }
    }

    public static IMap<U, V> Merge(IMap<U, V> th, IMap<U, V> other) {
      var a = FromIMap(th);
      var b = FromIMap(other);
      ImmutableDictionary<U, V> d = a.dict.SetItems(b.dict);
      return new Map<U, V>(d, a.hasNullKey || b.hasNullKey, b.hasNullKey ? b.nullValue : a.nullValue);
    }

    public static IMap<U, V> Subtract(IMap<U, V> th, ISet<U> keys) {
      var a = FromIMap(th);
      ImmutableDictionary<U, V> d = a.dict.RemoveRange(keys.Elements);
      return new Map<U, V>(d, a.hasNullKey && !keys.Contains<object>(null), a.nullValue);
    }

    public ISet<U> Keys {
      get {
        if (hasNullKey) {
          return Dafny.Set<U>.FromCollectionPlusOne(dict.Keys, default(U));
        } else {
          return Dafny.Set<U>.FromCollection(dict.Keys);
        }
      }
    }
    public ISet<V> Values {
      get {
        if (hasNullKey) {
          return Dafny.Set<V>.FromCollectionPlusOne(dict.Values, nullValue);
        } else {
          return Dafny.Set<V>.FromCollection(dict.Values);
        }
      }
    }

    public IEnumerable<IPair<U, V>> ItemEnumerable {
      get {
        if (hasNullKey) {
          yield return new Pair<U, V>(default(U), nullValue);
        }
        foreach (KeyValuePair<U, V> kvp in dict) {
          yield return new Pair<U, V>(kvp.Key, kvp.Value);
        }
      }
    }

    public static ISet<_System._ITuple2<U, V>> Items(IMap<U, V> m) {
      var result = new HashSet<_System._ITuple2<U, V>>();
      foreach (var item in m.ItemEnumerable) {
        result.Add(_System.Tuple2<U, V>.create(item.Car, item.Cdr));
      }
      return Dafny.Set<_System._ITuple2<U, V>>.FromCollection(result);
    }
  }

  public interface ISequence<out T> : IEnumerable<T> {
    long LongCount { get; }
    int Count { get; }
    [Obsolete("Use CloneAsArray() instead of Elements (both perform a copy).")]
    T[] Elements { get; }
    T[] CloneAsArray();
    IEnumerable<T> UniqueElements { get; }
    T Select(ulong index);
    T Select(long index);
    T Select(uint index);
    T Select(int index);
    T Select(BigInteger index);
    bool Contains<G>(G g);
    ISequence<T> Take(long m);
    ISequence<T> Take(ulong n);
    ISequence<T> Take(BigInteger n);
    ISequence<T> Drop(long m);
    ISequence<T> Drop(ulong n);
    ISequence<T> Drop(BigInteger n);
    ISequence<T> Subsequence(long lo, long hi);
    ISequence<T> Subsequence(long lo, ulong hi);
    ISequence<T> Subsequence(long lo, BigInteger hi);
    ISequence<T> Subsequence(ulong lo, long hi);
    ISequence<T> Subsequence(ulong lo, ulong hi);
    ISequence<T> Subsequence(ulong lo, BigInteger hi);
    ISequence<T> Subsequence(BigInteger lo, long hi);
    ISequence<T> Subsequence(BigInteger lo, ulong hi);
    ISequence<T> Subsequence(BigInteger lo, BigInteger hi);
    bool EqualsAux(ISequence<object> other);
    ISequence<U> DowncastClone<U>(Func<T, U> converter);
    string ToVerbatimString(bool asLiteral);
  }

  public abstract class Sequence<T> : ISequence<T> {
    public static readonly ISequence<T> Empty = new ArraySequence<T>(new T[0]);

    private static readonly TypeDescriptor<ISequence<T>> _TYPE = new Dafny.TypeDescriptor<ISequence<T>>(Empty);
    public static TypeDescriptor<ISequence<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static ISequence<T> Create(BigInteger length, System.Func<BigInteger, T> init) {
      var len = (int)length;
      var builder = ImmutableArray.CreateBuilder<T>(len);
      for (int i = 0; i < len; i++) {
        builder.Add(init(new BigInteger(i)));
      }
      return new ArraySequence<T>(builder.MoveToImmutable());
    }
    public static ISequence<T> FromArray(T[] values) {
      return new ArraySequence<T>(values);
    }
    public static ISequence<T> FromElements(params T[] values) {
      return new ArraySequence<T>(values);
    }
    public static ISequence<char> FromString(string s) {
      return new ArraySequence<char>(s.ToCharArray());
    }
    public static ISequence<Rune> UnicodeFromString(string s) {
      var runes = new List<Rune>();

      foreach (var rune in Rune.Enumerate(s)) {
        runes.Add(rune);
      }
      return new ArraySequence<Rune>(runes.ToArray());
    }

    public static ISequence<ISequence<char>> FromMainArguments(string[] args) {
      Dafny.ISequence<char>[] dafnyArgs = new Dafny.ISequence<char>[args.Length + 1];
      dafnyArgs[0] = Dafny.Sequence<char>.FromString("dotnet");
      for (var i = 0; i < args.Length; i++) {
        dafnyArgs[i + 1] = Dafny.Sequence<char>.FromString(args[i]);
      }

      return Sequence<ISequence<char>>.FromArray(dafnyArgs);
    }
    public static ISequence<ISequence<Rune>> UnicodeFromMainArguments(string[] args) {
      Dafny.ISequence<Rune>[] dafnyArgs = new Dafny.ISequence<Rune>[args.Length + 1];
      dafnyArgs[0] = Dafny.Sequence<Rune>.UnicodeFromString("dotnet");
      for (var i = 0; i < args.Length; i++) {
        dafnyArgs[i + 1] = Dafny.Sequence<Rune>.UnicodeFromString(args[i]);
      }

      return Sequence<ISequence<Rune>>.FromArray(dafnyArgs);
    }

    public ISequence<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is ISequence<U> th) {
        return th;
      } else {
        var values = new U[this.LongCount];
        for (long i = 0; i < this.LongCount; i++) {
          var val = converter(this.Select(i));
          values[i] = val;
        }
        return new ArraySequence<U>(values);
      }
    }
    public static ISequence<T> Update(ISequence<T> sequence, long index, T t) {
      T[] tmp = sequence.CloneAsArray();
      tmp[index] = t;
      return new ArraySequence<T>(tmp);
    }
    public static ISequence<T> Update(ISequence<T> sequence, ulong index, T t) {
      return Update(sequence, (long)index, t);
    }
    public static ISequence<T> Update(ISequence<T> sequence, BigInteger index, T t) {
      return Update(sequence, (long)index, t);
    }
    public static bool EqualUntil(ISequence<T> left, ISequence<T> right, int n) {
      for (int i = 0; i < n; i++) {
        if (!Equals(left.Select(i), right.Select(i))) {
          return false;
        }
      }
      return true;
    }
    public static bool IsPrefixOf(ISequence<T> left, ISequence<T> right) {
      int n = left.Count;
      return n <= right.Count && EqualUntil(left, right, n);
    }
    public static bool IsProperPrefixOf(ISequence<T> left, ISequence<T> right) {
      int n = left.Count;
      return n < right.Count && EqualUntil(left, right, n);
    }
    public static ISequence<T> Concat(ISequence<T> left, ISequence<T> right) {
      if (left.Count == 0) {
        return right;
      }
      if (right.Count == 0) {
        return left;
      }
      return new ConcatSequence<T>(left, right);
    }
    // Make Count a public abstract instead of LongCount, since the "array size is limited to a total of 4 billion
    // elements, and to a maximum index of 0X7FEFFFFF". Therefore, as a protection, limit this to int32.
    // https://docs.microsoft.com/en-us/dotnet/api/system.array
    public abstract int Count { get; }
    public long LongCount {
      get { return Count; }
    }
    // ImmutableElements cannot be public in the interface since ImmutableArray<T> leads to a
    // "covariant type T occurs in invariant position" error. There do not appear to be interfaces for ImmutableArray<T>
    // that resolve this.
    internal abstract ImmutableArray<T> ImmutableElements { get; }

    public T[] Elements { get { return CloneAsArray(); } }

    public T[] CloneAsArray() {
      return ImmutableElements.ToArray();
    }

    public IEnumerable<T> UniqueElements {
      get {
        return Set<T>.FromCollection(ImmutableElements).Elements;
      }
    }

    public IEnumerator<T> GetEnumerator() {
      foreach (var el in ImmutableElements) {
        yield return el;
      }
    }

    IEnumerator IEnumerable.GetEnumerator() {
      return GetEnumerator();
    }

    public T Select(ulong index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(long index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(uint index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(int index) {
      return ImmutableElements[index];
    }
    public T Select(BigInteger index) {
      return ImmutableElements[(int)index];
    }
    public bool Equals(ISequence<T> other) {
      return ReferenceEquals(this, other) || (Count == other.Count && EqualUntil(this, other, Count));
    }
    public override bool Equals(object other) {
      if (other is ISequence<T>) {
        return Equals((ISequence<T>)other);
      }
      var th = this as ISequence<object>;
      var oth = other as ISequence<object>;
      if (th != null && oth != null) {
        // see explanation in Set.Equals
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }
    public bool EqualsAux(ISequence<object> other) {
      var s = other as ISequence<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }
    public override int GetHashCode() {
      ImmutableArray<T> elmts = ImmutableElements;
      // https://devblogs.microsoft.com/dotnet/please-welcome-immutablearrayt/
      if (elmts.IsDefaultOrEmpty) {
        return 0;
      }

      var hashCode = 0;
      for (var i = 0; i < elmts.Length; i++) {
        hashCode = (hashCode << 3) | (hashCode >> 29) ^ Dafny.Helpers.GetHashCode(elmts[i]);
      }
      return hashCode;
    }
    public override string ToString() {
      if (typeof(T) == typeof(char)) {
        return string.Concat(this);
      } else {
        return "[" + string.Join(", ", ImmutableElements.Select(Dafny.Helpers.ToString)) + "]";
      }
    }

    public string ToVerbatimString(bool asLiteral) {
      var builder = new System.Text.StringBuilder();
      if (asLiteral) {
        builder.Append('"');
      }
      foreach (var c in this) {
        var rune = (Rune)(object)c;
        if (asLiteral) {
          builder.Append(Helpers.EscapeCharacter(rune));
        } else {
          builder.Append(char.ConvertFromUtf32(rune.Value));
        }
      }
      if (asLiteral) {
        builder.Append('"');
      }
      return builder.ToString();
    }

    public bool Contains<G>(G g) {
      if (g == null || g is T) {
        var t = (T)(object)g;
        return ImmutableElements.Contains(t);
      }
      return false;
    }
    public ISequence<T> Take(long m) {
      return Subsequence(0, m);
    }
    public ISequence<T> Take(ulong n) {
      return Take((long)n);
    }
    public ISequence<T> Take(BigInteger n) {
      return Take((long)n);
    }
    public ISequence<T> Drop(long m) {
      return Subsequence(m, Count);
    }
    public ISequence<T> Drop(ulong n) {
      return Drop((long)n);
    }
    public ISequence<T> Drop(BigInteger n) {
      return Drop((long)n);
    }
    public ISequence<T> Subsequence(long lo, long hi) {
      if (lo == 0 && hi == Count) {
        return this;
      }
      int startingIndex = checked((int)lo);
      var length = checked((int)hi) - startingIndex;
      return new ArraySequence<T>(ImmutableArray.Create<T>(ImmutableElements, startingIndex, length));
    }
    public ISequence<T> Subsequence(long lo, ulong hi) {
      return Subsequence(lo, (long)hi);
    }
    public ISequence<T> Subsequence(long lo, BigInteger hi) {
      return Subsequence(lo, (long)hi);
    }
    public ISequence<T> Subsequence(ulong lo, long hi) {
      return Subsequence((long)lo, hi);
    }
    public ISequence<T> Subsequence(ulong lo, ulong hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(ulong lo, BigInteger hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, long hi) {
      return Subsequence((long)lo, hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, ulong hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, BigInteger hi) {
      return Subsequence((long)lo, (long)hi);
    }
  }

  internal class ArraySequence<T> : Sequence<T> {
    private readonly ImmutableArray<T> elmts;

    internal ArraySequence(ImmutableArray<T> ee) {
      elmts = ee;
    }
    internal ArraySequence(T[] ee) {
      elmts = ImmutableArray.Create<T>(ee);
    }

    internal override ImmutableArray<T> ImmutableElements {
      get {
        return elmts;
      }
    }

    public override int Count {
      get {
        return elmts.Length;
      }
    }
  }

  internal class ConcatSequence<T> : Sequence<T> {
    // INVARIANT: Either left != null, right != null, and elmts's underlying array == null or
    // left == null, right == null, and elmts's underlying array != null
    internal volatile ISequence<T> left, right;
    internal ImmutableArray<T> elmts;
    private readonly int count;

    internal ConcatSequence(ISequence<T> left, ISequence<T> right) {
      this.left = left;
      this.right = right;
      this.count = left.Count + right.Count;
    }

    internal override ImmutableArray<T> ImmutableElements {
      get {
        // IsDefault returns true if the underlying array is a null reference
        // https://devblogs.microsoft.com/dotnet/please-welcome-immutablearrayt/
        if (elmts.IsDefault) {
          elmts = ComputeElements();
          // We don't need the original sequences anymore; let them be
          // garbage-collected
          left = null;
          right = null;
        }
        return elmts;
      }
    }

    public override int Count {
      get {
        return count;
      }
    }

    internal ImmutableArray<T> ComputeElements() {
      // Traverse the tree formed by all descendants which are ConcatSequences
      var ansBuilder = ImmutableArray.CreateBuilder<T>(count);
      var toVisit = new Stack<ISequence<T>>();
      var leftBuffer = left;
      var rightBuffer = right;
      if (left == null || right == null) {
        // elmts can't be .IsDefault while either left, or right are null
        return elmts;
      }
      toVisit.Push(rightBuffer);
      toVisit.Push(leftBuffer);

      while (toVisit.Count != 0) {
        var seq = toVisit.Pop();
        if (seq is ConcatSequence<T> cs && cs.elmts.IsDefault) {
          leftBuffer = cs.left;
          rightBuffer = cs.right;
          if (cs.left == null || cs.right == null) {
            // !cs.elmts.IsDefault, due to concurrent enumeration
            toVisit.Push(cs);
          } else {
            toVisit.Push(rightBuffer);
            toVisit.Push(leftBuffer);
          }
        } else {
          if (seq is Sequence<T> sq) {
            ansBuilder.AddRange(sq.ImmutableElements); // Optimized path for ImmutableArray
          } else {
            ansBuilder.AddRange(seq); // Slower path using IEnumerable
          }
        }
      }
      return ansBuilder.MoveToImmutable();
    }
  }

  public interface IPair<out A, out B> {
    A Car { get; }
    B Cdr { get; }
  }

  public class Pair<A, B> : IPair<A, B> {
    private A car;
    private B cdr;
    public A Car { get { return car; } }
    public B Cdr { get { return cdr; } }
    public Pair(A a, B b) {
      this.car = a;
      this.cdr = b;
    }
  }

  public class TypeDescriptor<T> {
    private readonly T initValue;
    public TypeDescriptor(T initValue) {
      this.initValue = initValue;
    }
    public T Default() {
      return initValue;
    }
  }

  public partial class Helpers {
    public static int GetHashCode<G>(G g) {
      return g == null ? 1001 : g.GetHashCode();
    }

    public static int ToIntChecked(BigInteger i, string msg) {
      if (i > Int32.MaxValue || i < Int32.MinValue) {
        if (msg == null) {
          msg = "value out of range for a 32-bit int";
        }

        throw new HaltException(msg + ": " + i);
      }
      return (int)i;
    }
    public static int ToIntChecked(long i, string msg) {
      if (i > Int32.MaxValue || i < Int32.MinValue) {
        if (msg == null) {
          msg = "value out of range for a 32-bit int";
        }

        throw new HaltException(msg + ": " + i);
      }
      return (int)i;
    }
    public static int ToIntChecked(int i, string msg) {
      return i;
    }

    public static string ToString<G>(G g) {
      if (g == null) {
        return "null";
      } else if (g is bool) {
        return (bool)(object)g ? "true" : "false";  // capitalize boolean literals like in Dafny
      } else if (g is Rune) {
        return "'" + EscapeCharacter((Rune)(object)g) + "'";
      } else {
        return g.ToString();
      }
    }

    public static string EscapeCharacter(Rune r) {
      switch (r.Value) {
        case '\n': return "\\n";
        case '\r': return "\\r";
        case '\t': return "\\t";
        case '\0': return "\\0";
        case '\'': return "\\'";
        case '\"': return "\\\"";
        case '\\': return "\\\\";
        default: return r.ToString();
      };
    }

    public static void Print<G>(G g) {
      System.Console.Write(ToString(g));
    }

    public static readonly TypeDescriptor<bool> BOOL = new TypeDescriptor<bool>(false);
    public static readonly TypeDescriptor<char> CHAR = new TypeDescriptor<char>('D');  // See CharType.DefaultValue in Dafny source code
    public static readonly TypeDescriptor<Rune> RUNE = new TypeDescriptor<Rune>(new Rune('D'));  // See CharType.DefaultValue in Dafny source code
    public static readonly TypeDescriptor<BigInteger> INT = new TypeDescriptor<BigInteger>(BigInteger.Zero);
    public static readonly TypeDescriptor<BigRational> REAL = new TypeDescriptor<BigRational>(BigRational.ZERO);
    public static readonly TypeDescriptor<byte> UINT8 = new TypeDescriptor<byte>(0);
    public static readonly TypeDescriptor<ushort> UINT16 = new TypeDescriptor<ushort>(0);
    public static readonly TypeDescriptor<uint> UINT32 = new TypeDescriptor<uint>(0);
    public static readonly TypeDescriptor<ulong> UINT64 = new TypeDescriptor<ulong>(0);

    public static TypeDescriptor<T> NULL<T>() where T : class {
      return new TypeDescriptor<T>(null);
    }

    public static TypeDescriptor<A[]> ARRAY<A>() {
      return new TypeDescriptor<A[]>(new A[0]);
    }

    public static bool Quantifier<T>(IEnumerable<T> vals, bool frall, System.Predicate<T> pred) {
      foreach (var u in vals) {
        if (pred(u) != frall) { return !frall; }
      }
      return frall;
    }
    // Enumerating other collections
    public static IEnumerable<bool> AllBooleans() {
      yield return false;
      yield return true;
    }
    public static IEnumerable<char> AllChars() {
      for (int i = 0; i < 0x1_0000; i++) {
        yield return (char)i;
      }
    }
    public static IEnumerable<Rune> AllUnicodeChars() {
      for (int i = 0; i < 0xD800; i++) {
        yield return new Rune(i);
      }
      for (int i = 0xE000; i < 0x11_0000; i++) {
        yield return new Rune(i);
      }
    }
    public static IEnumerable<BigInteger> AllIntegers() {
      yield return new BigInteger(0);
      for (var j = new BigInteger(1); ; j++) {
        yield return j;
        yield return -j;
      }
    }
    public static IEnumerable<BigInteger> IntegerRange(Nullable<BigInteger> lo, Nullable<BigInteger> hi) {
      if (lo == null) {
        for (var j = (BigInteger)hi; true;) {
          j--;
          yield return j;
        }
      } else if (hi == null) {
        for (var j = (BigInteger)lo; true; j++) {
          yield return j;
        }
      } else {
        for (var j = (BigInteger)lo; j < hi; j++) {
          yield return j;
        }
      }
    }
    public static IEnumerable<T> SingleValue<T>(T e) {
      yield return e;
    }
    // pre: b != 0
    // post: result == a/b, as defined by Euclidean Division (http://en.wikipedia.org/wiki/Modulo_operation)
    public static sbyte EuclideanDivision_sbyte(sbyte a, sbyte b) {
      return (sbyte)EuclideanDivision_int(a, b);
    }
    public static short EuclideanDivision_short(short a, short b) {
      return (short)EuclideanDivision_int(a, b);
    }
    public static int EuclideanDivision_int(int a, int b) {
      if (0 <= a) {
        if (0 <= b) {
          // +a +b: a/b
          return (int)(((uint)(a)) / ((uint)(b)));
        } else {
          // +a -b: -(a/(-b))
          return -((int)(((uint)(a)) / ((uint)(unchecked(-b)))));
        }
      } else {
        if (0 <= b) {
          // -a +b: -((-a-1)/b) - 1
          return -((int)(((uint)(-(a + 1))) / ((uint)(b)))) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return ((int)(((uint)(-(a + 1))) / ((uint)(unchecked(-b))))) + 1;
        }
      }
    }
    public static long EuclideanDivision_long(long a, long b) {
      if (0 <= a) {
        if (0 <= b) {
          // +a +b: a/b
          return (long)(((ulong)(a)) / ((ulong)(b)));
        } else {
          // +a -b: -(a/(-b))
          return -((long)(((ulong)(a)) / ((ulong)(unchecked(-b)))));
        }
      } else {
        if (0 <= b) {
          // -a +b: -((-a-1)/b) - 1
          return -((long)(((ulong)(-(a + 1))) / ((ulong)(b)))) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return ((long)(((ulong)(-(a + 1))) / ((ulong)(unchecked(-b))))) + 1;
        }
      }
    }
    public static BigInteger EuclideanDivision(BigInteger a, BigInteger b) {
      if (0 <= a.Sign) {
        if (0 <= b.Sign) {
          // +a +b: a/b
          return BigInteger.Divide(a, b);
        } else {
          // +a -b: -(a/(-b))
          return BigInteger.Negate(BigInteger.Divide(a, BigInteger.Negate(b)));
        }
      } else {
        if (0 <= b.Sign) {
          // -a +b: -((-a-1)/b) - 1
          return BigInteger.Negate(BigInteger.Divide(BigInteger.Negate(a) - 1, b)) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return BigInteger.Divide(BigInteger.Negate(a) - 1, BigInteger.Negate(b)) + 1;
        }
      }
    }
    // pre: b != 0
    // post: result == a%b, as defined by Euclidean Division (http://en.wikipedia.org/wiki/Modulo_operation)
    public static sbyte EuclideanModulus_sbyte(sbyte a, sbyte b) {
      return (sbyte)EuclideanModulus_int(a, b);
    }
    public static short EuclideanModulus_short(short a, short b) {
      return (short)EuclideanModulus_int(a, b);
    }
    public static int EuclideanModulus_int(int a, int b) {
      uint bp = (0 <= b) ? (uint)b : (uint)(unchecked(-b));
      if (0 <= a) {
        // +a: a % b'
        return (int)(((uint)a) % bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        uint c = ((uint)(unchecked(-a))) % bp;
        return (int)(c == 0 ? c : bp - c);
      }
    }
    public static long EuclideanModulus_long(long a, long b) {
      ulong bp = (0 <= b) ? (ulong)b : (ulong)(unchecked(-b));
      if (0 <= a) {
        // +a: a % b'
        return (long)(((ulong)a) % bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        ulong c = ((ulong)(unchecked(-a))) % bp;
        return (long)(c == 0 ? c : bp - c);
      }
    }
    public static BigInteger EuclideanModulus(BigInteger a, BigInteger b) {
      var bp = BigInteger.Abs(b);
      if (0 <= a.Sign) {
        // +a: a % b'
        return BigInteger.Remainder(a, bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        var c = BigInteger.Remainder(BigInteger.Negate(a), bp);
        return c.IsZero ? c : BigInteger.Subtract(bp, c);
      }
    }

    public static U CastConverter<T, U>(T t) {
      return (U)(object)t;
    }

    public static Sequence<T> SeqFromArray<T>(T[] array) {
      return new ArraySequence<T>(array);
    }
    // In .NET version 4.5, it is possible to mark a method with "AggressiveInlining", which says to inline the
    // method if possible.  Method "ExpressionSequence" would be a good candidate for it:
    // [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static U ExpressionSequence<T, U>(T t, U u) {
      return u;
    }

    public static U Let<T, U>(T t, Func<T, U> f) {
      return f(t);
    }

    public static A Id<A>(A a) {
      return a;
    }

    public static void WithHaltHandling(Action action) {
      try {
        action();
      } catch (HaltException e) {
        Console.WriteLine("[Program halted] " + e.Message);
        // This is unfriendly given that Dafny's C# compiler will
        // invoke the compiled main method directly,
        // so we might be exiting the whole Dafny process here.
        // That's the best we can do until Dafny main methods support
        // a return value though (https://github.com/dafny-lang/dafny/issues/2699).
        // If we just set Environment.ExitCode here, the Dafny CLI
        // will just override that with 0.
        Environment.Exit(1);
      }
    }

    public static Rune AddRunes(Rune left, Rune right) {
      return (Rune)(left.Value + right.Value);
    }

    public static Rune SubtractRunes(Rune left, Rune right) {
      return (Rune)(left.Value - right.Value);
    }

    public static uint Bv32ShiftLeft(uint a, int amount) {
      return 32 <= amount ? 0 : a << amount;
    }
    public static ulong Bv64ShiftLeft(ulong a, int amount) {
      return 64 <= amount ? 0 : a << amount;
    }

    public static uint Bv32ShiftRight(uint a, int amount) {
      return 32 <= amount ? 0 : a >> amount;
    }
    public static ulong Bv64ShiftRight(ulong a, int amount) {
      return 64 <= amount ? 0 : a >> amount;
    }
  }

  public class BigOrdinal {
    public static bool IsLimit(BigInteger ord) {
      return ord == 0;
    }
    public static bool IsSucc(BigInteger ord) {
      return 0 < ord;
    }
    public static BigInteger Offset(BigInteger ord) {
      return ord;
    }
    public static bool IsNat(BigInteger ord) {
      return true;  // at run time, every ORDINAL is a natural number
    }
  }

  public struct BigRational {
    public static readonly BigRational ZERO = new BigRational(0);

    // We need to deal with the special case "num == 0 && den == 0", because
    // that's what C#'s default struct constructor will produce for BigRational. :(
    // To deal with it, we ignore "den" when "num" is 0.
    public readonly BigInteger num, den;  // invariant 1 <= den || (num == 0 && den == 0)

    public override string ToString() {
      if (num.IsZero || den.IsOne) {
        return string.Format("{0}.0", num);
      } else if (DividesAPowerOf10(den, out var factor, out var log10)) {
        var n = num * factor;
        string sign;
        string digits;
        if (n.Sign < 0) {
          sign = "-"; digits = (-n).ToString();
        } else {
          sign = ""; digits = n.ToString();
        }
        if (log10 < digits.Length) {
          var digitCount = digits.Length - log10;
          return string.Format("{0}{1}.{2}", sign, digits.Substring(0, digitCount), digits.Substring(digitCount));
        } else {
          return string.Format("{0}0.{1}{2}", sign, new string('0', log10 - digits.Length), digits);
        }
      } else {
        return string.Format("({0}.0 / {1}.0)", num, den);
      }
    }
    public static bool IsPowerOf10(BigInteger x, out int log10) {
      log10 = 0;
      if (x.IsZero) {
        return false;
      }
      while (true) {  // invariant: x != 0 && x * 10^log10 == old(x)
        if (x.IsOne) {
          return true;
        } else if (x % 10 == 0) {
          log10++;
          x /= 10;
        } else {
          return false;
        }
      }
    }
    /// <summary>
    /// If this method return true, then
    ///     10^log10 == factor * i
    /// Otherwise, factor and log10 should not be used.
    /// </summary>
    public static bool DividesAPowerOf10(BigInteger i, out BigInteger factor, out int log10) {
      factor = BigInteger.One;
      log10 = 0;
      if (i <= 0) {
        return false;
      }

      BigInteger ten = 10;
      BigInteger five = 5;
      BigInteger two = 2;

      // invariant: 1 <= i && i * 10^log10 == factor * old(i)
      while (i % ten == 0) {
        i /= ten;
        log10++;
      }

      while (i % five == 0) {
        i /= five;
        factor *= two;
        log10++;
      }
      while (i % two == 0) {
        i /= two;
        factor *= five;
        log10++;
      }

      return i == BigInteger.One;
    }

    public BigRational(int n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(uint n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(long n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(ulong n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(BigInteger n, BigInteger d) {
      // requires 1 <= d
      num = n;
      den = d;
    }
    /// <summary>
    /// Construct an exact rational representation of a double value.
    /// Throw an exception on NaN or infinite values. Does not support
    /// subnormal values, though it would be possible to extend it to.
    /// </summary>
    public BigRational(double n) {
      if (Double.IsNaN(n)) {
        throw new ArgumentException("Can't convert NaN to a rational.");
      }
      if (Double.IsInfinity(n)) {
        throw new ArgumentException(
          "Can't convert +/- infinity to a rational.");
      }

      // Double-specific values
      const int exptBias = 1023;
      const ulong signMask = 0x8000000000000000;
      const ulong exptMask = 0x7FF0000000000000;
      const ulong mantMask = 0x000FFFFFFFFFFFFF;
      const int mantBits = 52;
      ulong bits = BitConverter.ToUInt64(BitConverter.GetBytes(n), 0);

      // Generic conversion
      bool isNeg = (bits & signMask) != 0;
      int expt = ((int)((bits & exptMask) >> mantBits)) - exptBias;
      var mant = (bits & mantMask);

      if (expt == -exptBias && mant != 0) {
        throw new ArgumentException(
          "Can't convert a subnormal value to a rational (yet).");
      }

      var one = BigInteger.One;
      var negFactor = isNeg ? BigInteger.Negate(one) : one;
      var two = new BigInteger(2);
      var exptBI = BigInteger.Pow(two, Math.Abs(expt));
      var twoToMantBits = BigInteger.Pow(two, mantBits);
      var mantNum = negFactor * (twoToMantBits + new BigInteger(mant));
      if (expt == -exptBias && mant == 0) {
        num = den = 0;
      } else if (expt < 0) {
        num = mantNum;
        den = twoToMantBits * exptBI;
      } else {
        num = exptBI * mantNum;
        den = twoToMantBits;
      }
    }
    public BigInteger ToBigInteger() {
      if (num.IsZero || den.IsOne) {
        return num;
      } else if (0 < num.Sign) {
        return num / den;
      } else {
        return (num - den + 1) / den;
      }
    }

    public bool IsInteger() {
      var floored = new BigRational(this.ToBigInteger(), BigInteger.One);
      return this == floored;
    }

    /// <summary>
    /// Returns values such that aa/dd == a and bb/dd == b.
    /// </summary>
    private static void Normalize(BigRational a, BigRational b, out BigInteger aa, out BigInteger bb, out BigInteger dd) {
      if (a.num.IsZero) {
        aa = a.num;
        bb = b.num;
        dd = b.den;
      } else if (b.num.IsZero) {
        aa = a.num;
        dd = a.den;
        bb = b.num;
      } else {
        var gcd = BigInteger.GreatestCommonDivisor(a.den, b.den);
        var xx = a.den / gcd;
        var yy = b.den / gcd;
        // We now have a == a.num / (xx * gcd) and b == b.num / (yy * gcd).
        aa = a.num * yy;
        bb = b.num * xx;
        dd = a.den * yy;
      }
    }
    public int CompareTo(BigRational that) {
      // simple things first
      int asign = this.num.Sign;
      int bsign = that.num.Sign;
      if (asign < 0 && 0 <= bsign) {
        return -1;
      } else if (asign <= 0 && 0 < bsign) {
        return -1;
      } else if (bsign < 0 && 0 <= asign) {
        return 1;
      } else if (bsign <= 0 && 0 < asign) {
        return 1;
      }

      Normalize(this, that, out var aa, out var bb, out var dd);
      return aa.CompareTo(bb);
    }
    public int Sign {
      get {
        return num.Sign;
      }
    }
    public override int GetHashCode() {
      return num.GetHashCode() + 29 * den.GetHashCode();
    }
    public override bool Equals(object obj) {
      if (obj is BigRational) {
        return this == (BigRational)obj;
      } else {
        return false;
      }
    }
    public static bool operator ==(BigRational a, BigRational b) {
      return a.CompareTo(b) == 0;
    }
    public static bool operator !=(BigRational a, BigRational b) {
      return a.CompareTo(b) != 0;
    }
    public static bool operator >(BigRational a, BigRational b) {
      return a.CompareTo(b) > 0;
    }
    public static bool operator >=(BigRational a, BigRational b) {
      return a.CompareTo(b) >= 0;
    }
    public static bool operator <(BigRational a, BigRational b) {
      return a.CompareTo(b) < 0;
    }
    public static bool operator <=(BigRational a, BigRational b) {
      return a.CompareTo(b) <= 0;
    }
    public static BigRational operator +(BigRational a, BigRational b) {
      Normalize(a, b, out var aa, out var bb, out var dd);
      return new BigRational(aa + bb, dd);
    }
    public static BigRational operator -(BigRational a, BigRational b) {
      Normalize(a, b, out var aa, out var bb, out var dd);
      return new BigRational(aa - bb, dd);
    }
    public static BigRational operator -(BigRational a) {
      return new BigRational(-a.num, a.den);
    }
    public static BigRational operator *(BigRational a, BigRational b) {
      return new BigRational(a.num * b.num, a.den * b.den);
    }
    public static BigRational operator /(BigRational a, BigRational b) {
      // Compute the reciprocal of b
      BigRational bReciprocal;
      if (0 < b.num.Sign) {
        bReciprocal = new BigRational(b.den, b.num);
      } else {
        // this is the case b.num < 0
        bReciprocal = new BigRational(-b.den, -b.num);
      }
      return a * bReciprocal;
    }
  }

  public class HaltException : Exception {
    public HaltException(object message) : base(message.ToString()) {
    }
  }
}
// Dafny program systemModulePopulator.dfy compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

#if ISDAFNYRUNTIMELIB
using System;
using System.Numerics;
using System.Collections;
#endif
#if ISDAFNYRUNTIMELIB
namespace Dafny {
  internal class ArrayHelpers {
    public static T[] InitNewArray1<T>(T z, BigInteger size0) {
      int s0 = (int)size0;
      T[] a = new T[s0];
      for (int i0 = 0; i0 < s0; i0++) {
        a[i0] = z;
      }
      return a;
    }
    public static T[,] InitNewArray2<T>(T z, BigInteger size0, BigInteger size1) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      T[,] a = new T[s0,s1];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          a[i0,i1] = z;
        }
      }
      return a;
    }
    public static T[,,] InitNewArray3<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      T[,,] a = new T[s0,s1,s2];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            a[i0,i1,i2] = z;
          }
        }
      }
      return a;
    }
    public static T[,,,] InitNewArray4<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      T[,,,] a = new T[s0,s1,s2,s3];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              a[i0,i1,i2,i3] = z;
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,] InitNewArray5<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      T[,,,,] a = new T[s0,s1,s2,s3,s4];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                a[i0,i1,i2,i3,i4] = z;
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,] InitNewArray6<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      T[,,,,,] a = new T[s0,s1,s2,s3,s4,s5];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  a[i0,i1,i2,i3,i4,i5] = z;
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,] InitNewArray7<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      T[,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    a[i0,i1,i2,i3,i4,i5,i6] = z;
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,] InitNewArray8<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      T[,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      a[i0,i1,i2,i3,i4,i5,i6,i7] = z;
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,] InitNewArray9<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      T[,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        a[i0,i1,i2,i3,i4,i5,i6,i7,i8] = z;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,] InitNewArray10<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      T[,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9] = z;
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,] InitNewArray11<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      T[,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10] = z;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,] InitNewArray12<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      T[,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11] = z;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,] InitNewArray13<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      T[,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12] = z;
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,] InitNewArray14<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      T[,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13] = z;
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,,] InitNewArray15<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13, BigInteger size14) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      int s14 = (int)size14;
      T[,,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  for (int i14 = 0; i14 < s14; i14++) {
                                    a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14] = z;
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,,,] InitNewArray16<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13, BigInteger size14, BigInteger size15) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      int s14 = (int)size14;
      int s15 = (int)size15;
      T[,,,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  for (int i14 = 0; i14 < s14; i14++) {
                                    for (int i15 = 0; i15 < s15; i15++) {
                                      a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14,i15] = z;
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
  }
} // end of namespace Dafny
internal static class FuncExtensions {
  public static Func<UResult> DowncastClone<TResult, UResult>(this Func<TResult> F, Func<TResult, UResult> ResConv) {
    return () => ResConv(F());
  }
  public static Func<U, UResult> DowncastClone<T, TResult, U, UResult>(this Func<T, TResult> F, Func<U, T> ArgConv, Func<TResult, UResult> ResConv) {
    return arg => ResConv(F(ArgConv(arg)));
  }
  public static Func<U1, U2, UResult> DowncastClone<T1, T2, TResult, U1, U2, UResult>(this Func<T1, T2, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<TResult, UResult> ResConv) {
    return (arg1, arg2) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2)));
  }
  public static Func<U1, U2, U3, UResult> DowncastClone<T1, T2, T3, TResult, U1, U2, U3, UResult>(this Func<T1, T2, T3, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3)));
  }
  public static Func<U1, U2, U3, U4, UResult> DowncastClone<T1, T2, T3, T4, TResult, U1, U2, U3, U4, UResult>(this Func<T1, T2, T3, T4, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4)));
  }
  public static Func<U1, U2, U3, U4, U5, UResult> DowncastClone<T1, T2, T3, T4, T5, TResult, U1, U2, U3, U4, U5, UResult>(this Func<T1, T2, T3, T4, T5, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, TResult, U1, U2, U3, U4, U5, U6, UResult>(this Func<T1, T2, T3, T4, T5, T6, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, TResult, U1, U2, U3, U4, U5, U6, U7, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, TResult, U1, U2, U3, U4, U5, U6, U7, U8, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<U15, T15> ArgConv15, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14, arg15) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14), ArgConv15(arg15)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<U15, T15> ArgConv15, Func<U16, T16> ArgConv16, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14, arg15, arg16) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14), ArgConv15(arg15), ArgConv16(arg16)));
  }
}
// end of class FuncExtensions
#endif
namespace _System {

  public partial class nat {
    private static readonly Dafny.TypeDescriptor<BigInteger> _TYPE = new Dafny.TypeDescriptor<BigInteger>(BigInteger.Zero);
    public static Dafny.TypeDescriptor<BigInteger> _TypeDescriptor() {
      return _TYPE;
    }
    public static bool _Is(BigInteger __source) {
      BigInteger _0_x = __source;
      return (_0_x).Sign != -1;
    }
  }

  public interface _ITuple2<out T0, out T1> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    _ITuple2<__T0, __T1> DowncastClone<__T0, __T1>(Func<T0, __T0> converter0, Func<T1, __T1> converter1);
  }
  public class Tuple2<T0, T1> : _ITuple2<T0, T1> {
    public readonly T0 __0;
    public readonly T1 __1;
    public Tuple2(T0 _0, T1 _1) {
      this.__0 = _0;
      this.__1 = _1;
    }
    public _ITuple2<__T0, __T1> DowncastClone<__T0, __T1>(Func<T0, __T0> converter0, Func<T1, __T1> converter1) {
      if (this is _ITuple2<__T0, __T1> dt) { return dt; }
      return new Tuple2<__T0, __T1>(converter0(__0), converter1(__1));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple2<T0, T1>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ")";
      return s;
    }
    public static _System._ITuple2<T0, T1> Default(T0 _default_T0, T1 _default_T1) {
      return create(_default_T0, _default_T1);
    }
    public static Dafny.TypeDescriptor<_System._ITuple2<T0, T1>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1) {
      return new Dafny.TypeDescriptor<_System._ITuple2<T0, T1>>(_System.Tuple2<T0, T1>.Default(_td_T0.Default(), _td_T1.Default()));
    }
    public static _ITuple2<T0, T1> create(T0 _0, T1 _1) {
      return new Tuple2<T0, T1>(_0, _1);
    }
    public static _ITuple2<T0, T1> create____hMake2(T0 _0, T1 _1) {
      return create(_0, _1);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
  }

  public interface _ITuple0 {
    _ITuple0 DowncastClone();
  }
  public class Tuple0 : _ITuple0 {
    public Tuple0() {
    }
    public _ITuple0 DowncastClone() {
      if (this is _ITuple0 dt) { return dt; }
      return new Tuple0();
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple0;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      return "()";
    }
    private static readonly _System._ITuple0 theDefault = create();
    public static _System._ITuple0 Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<_System._ITuple0> _TYPE = new Dafny.TypeDescriptor<_System._ITuple0>(_System.Tuple0.Default());
    public static Dafny.TypeDescriptor<_System._ITuple0> _TypeDescriptor() {
      return _TYPE;
    }
    public static _ITuple0 create() {
      return new Tuple0();
    }
    public static _ITuple0 create____hMake0() {
      return create();
    }
    public static System.Collections.Generic.IEnumerable<_ITuple0> AllSingletonConstructors {
      get {
        yield return Tuple0.create();
      }
    }
  }

  public interface _ITuple1<out T0> {
    T0 dtor__0 { get; }
    _ITuple1<__T0> DowncastClone<__T0>(Func<T0, __T0> converter0);
  }
  public class Tuple1<T0> : _ITuple1<T0> {
    public readonly T0 __0;
    public Tuple1(T0 _0) {
      this.__0 = _0;
    }
    public _ITuple1<__T0> DowncastClone<__T0>(Func<T0, __T0> converter0) {
      if (this is _ITuple1<__T0> dt) { return dt; }
      return new Tuple1<__T0>(converter0(__0));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple1<T0>;
      return oth != null && object.Equals(this.__0, oth.__0);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ")";
      return s;
    }
    public static _System._ITuple1<T0> Default(T0 _default_T0) {
      return create(_default_T0);
    }
    public static Dafny.TypeDescriptor<_System._ITuple1<T0>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0) {
      return new Dafny.TypeDescriptor<_System._ITuple1<T0>>(_System.Tuple1<T0>.Default(_td_T0.Default()));
    }
    public static _ITuple1<T0> create(T0 _0) {
      return new Tuple1<T0>(_0);
    }
    public static _ITuple1<T0> create____hMake1(T0 _0) {
      return create(_0);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
  }

  public interface _ITuple3<out T0, out T1, out T2> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    _ITuple3<__T0, __T1, __T2> DowncastClone<__T0, __T1, __T2>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2);
  }
  public class Tuple3<T0, T1, T2> : _ITuple3<T0, T1, T2> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public Tuple3(T0 _0, T1 _1, T2 _2) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
    }
    public _ITuple3<__T0, __T1, __T2> DowncastClone<__T0, __T1, __T2>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2) {
      if (this is _ITuple3<__T0, __T1, __T2> dt) { return dt; }
      return new Tuple3<__T0, __T1, __T2>(converter0(__0), converter1(__1), converter2(__2));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple3<T0, T1, T2>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ")";
      return s;
    }
    public static _System._ITuple3<T0, T1, T2> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2) {
      return create(_default_T0, _default_T1, _default_T2);
    }
    public static Dafny.TypeDescriptor<_System._ITuple3<T0, T1, T2>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2) {
      return new Dafny.TypeDescriptor<_System._ITuple3<T0, T1, T2>>(_System.Tuple3<T0, T1, T2>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default()));
    }
    public static _ITuple3<T0, T1, T2> create(T0 _0, T1 _1, T2 _2) {
      return new Tuple3<T0, T1, T2>(_0, _1, _2);
    }
    public static _ITuple3<T0, T1, T2> create____hMake3(T0 _0, T1 _1, T2 _2) {
      return create(_0, _1, _2);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
  }

  public interface _ITuple4<out T0, out T1, out T2, out T3> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    _ITuple4<__T0, __T1, __T2, __T3> DowncastClone<__T0, __T1, __T2, __T3>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3);
  }
  public class Tuple4<T0, T1, T2, T3> : _ITuple4<T0, T1, T2, T3> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public Tuple4(T0 _0, T1 _1, T2 _2, T3 _3) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
    }
    public _ITuple4<__T0, __T1, __T2, __T3> DowncastClone<__T0, __T1, __T2, __T3>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3) {
      if (this is _ITuple4<__T0, __T1, __T2, __T3> dt) { return dt; }
      return new Tuple4<__T0, __T1, __T2, __T3>(converter0(__0), converter1(__1), converter2(__2), converter3(__3));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple4<T0, T1, T2, T3>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ")";
      return s;
    }
    public static _System._ITuple4<T0, T1, T2, T3> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3);
    }
    public static Dafny.TypeDescriptor<_System._ITuple4<T0, T1, T2, T3>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3) {
      return new Dafny.TypeDescriptor<_System._ITuple4<T0, T1, T2, T3>>(_System.Tuple4<T0, T1, T2, T3>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default()));
    }
    public static _ITuple4<T0, T1, T2, T3> create(T0 _0, T1 _1, T2 _2, T3 _3) {
      return new Tuple4<T0, T1, T2, T3>(_0, _1, _2, _3);
    }
    public static _ITuple4<T0, T1, T2, T3> create____hMake4(T0 _0, T1 _1, T2 _2, T3 _3) {
      return create(_0, _1, _2, _3);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
  }

  public interface _ITuple5<out T0, out T1, out T2, out T3, out T4> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    _ITuple5<__T0, __T1, __T2, __T3, __T4> DowncastClone<__T0, __T1, __T2, __T3, __T4>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4);
  }
  public class Tuple5<T0, T1, T2, T3, T4> : _ITuple5<T0, T1, T2, T3, T4> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public Tuple5(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
    }
    public _ITuple5<__T0, __T1, __T2, __T3, __T4> DowncastClone<__T0, __T1, __T2, __T3, __T4>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4) {
      if (this is _ITuple5<__T0, __T1, __T2, __T3, __T4> dt) { return dt; }
      return new Tuple5<__T0, __T1, __T2, __T3, __T4>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple5<T0, T1, T2, T3, T4>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ")";
      return s;
    }
    public static _System._ITuple5<T0, T1, T2, T3, T4> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4);
    }
    public static Dafny.TypeDescriptor<_System._ITuple5<T0, T1, T2, T3, T4>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4) {
      return new Dafny.TypeDescriptor<_System._ITuple5<T0, T1, T2, T3, T4>>(_System.Tuple5<T0, T1, T2, T3, T4>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default()));
    }
    public static _ITuple5<T0, T1, T2, T3, T4> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      return new Tuple5<T0, T1, T2, T3, T4>(_0, _1, _2, _3, _4);
    }
    public static _ITuple5<T0, T1, T2, T3, T4> create____hMake5(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      return create(_0, _1, _2, _3, _4);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
  }

  public interface _ITuple6<out T0, out T1, out T2, out T3, out T4, out T5> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5);
  }
  public class Tuple6<T0, T1, T2, T3, T4, T5> : _ITuple6<T0, T1, T2, T3, T4, T5> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public Tuple6(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
    }
    public _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5) {
      if (this is _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> dt) { return dt; }
      return new Tuple6<__T0, __T1, __T2, __T3, __T4, __T5>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple6<T0, T1, T2, T3, T4, T5>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ")";
      return s;
    }
    public static _System._ITuple6<T0, T1, T2, T3, T4, T5> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5);
    }
    public static Dafny.TypeDescriptor<_System._ITuple6<T0, T1, T2, T3, T4, T5>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5) {
      return new Dafny.TypeDescriptor<_System._ITuple6<T0, T1, T2, T3, T4, T5>>(_System.Tuple6<T0, T1, T2, T3, T4, T5>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default()));
    }
    public static _ITuple6<T0, T1, T2, T3, T4, T5> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      return new Tuple6<T0, T1, T2, T3, T4, T5>(_0, _1, _2, _3, _4, _5);
    }
    public static _ITuple6<T0, T1, T2, T3, T4, T5> create____hMake6(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      return create(_0, _1, _2, _3, _4, _5);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
  }

  public interface _ITuple7<out T0, out T1, out T2, out T3, out T4, out T5, out T6> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6);
  }
  public class Tuple7<T0, T1, T2, T3, T4, T5, T6> : _ITuple7<T0, T1, T2, T3, T4, T5, T6> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public Tuple7(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
    }
    public _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6) {
      if (this is _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> dt) { return dt; }
      return new Tuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple7<T0, T1, T2, T3, T4, T5, T6>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ")";
      return s;
    }
    public static _System._ITuple7<T0, T1, T2, T3, T4, T5, T6> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6);
    }
    public static Dafny.TypeDescriptor<_System._ITuple7<T0, T1, T2, T3, T4, T5, T6>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6) {
      return new Dafny.TypeDescriptor<_System._ITuple7<T0, T1, T2, T3, T4, T5, T6>>(_System.Tuple7<T0, T1, T2, T3, T4, T5, T6>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default()));
    }
    public static _ITuple7<T0, T1, T2, T3, T4, T5, T6> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      return new Tuple7<T0, T1, T2, T3, T4, T5, T6>(_0, _1, _2, _3, _4, _5, _6);
    }
    public static _ITuple7<T0, T1, T2, T3, T4, T5, T6> create____hMake7(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      return create(_0, _1, _2, _3, _4, _5, _6);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
  }

  public interface _ITuple8<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7);
  }
  public class Tuple8<T0, T1, T2, T3, T4, T5, T6, T7> : _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public Tuple8(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
    }
    public _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7) {
      if (this is _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> dt) { return dt; }
      return new Tuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ")";
      return s;
    }
    public static _System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7);
    }
    public static Dafny.TypeDescriptor<_System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7) {
      return new Dafny.TypeDescriptor<_System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7>>(_System.Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default()));
    }
    public static _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      return new Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>(_0, _1, _2, _3, _4, _5, _6, _7);
    }
    public static _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> create____hMake8(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
  }

  public interface _ITuple9<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8);
  }
  public class Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> : _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public Tuple9(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
    }
    public _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8) {
      if (this is _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> dt) { return dt; }
      return new Tuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ")";
      return s;
    }
    public static _System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8);
    }
    public static Dafny.TypeDescriptor<_System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8) {
      return new Dafny.TypeDescriptor<_System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>>(_System.Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default()));
    }
    public static _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      return new Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>(_0, _1, _2, _3, _4, _5, _6, _7, _8);
    }
    public static _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> create____hMake9(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
  }

  public interface _ITuple10<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9);
  }
  public class Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> : _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public Tuple10(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
    }
    public _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9) {
      if (this is _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> dt) { return dt; }
      return new Tuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ")";
      return s;
    }
    public static _System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9);
    }
    public static Dafny.TypeDescriptor<_System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9) {
      return new Dafny.TypeDescriptor<_System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>>(_System.Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default()));
    }
    public static _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      return new Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9);
    }
    public static _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> create____hMake10(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
  }

  public interface _ITuple11<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10);
  }
  public class Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> : _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public Tuple11(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
    }
    public _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10) {
      if (this is _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> dt) { return dt; }
      return new Tuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ")";
      return s;
    }
    public static _System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10);
    }
    public static Dafny.TypeDescriptor<_System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10) {
      return new Dafny.TypeDescriptor<_System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>>(_System.Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default()));
    }
    public static _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      return new Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10);
    }
    public static _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> create____hMake11(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
  }

  public interface _ITuple12<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11);
  }
  public class Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> : _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public Tuple12(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
    }
    public _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11) {
      if (this is _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> dt) { return dt; }
      return new Tuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ")";
      return s;
    }
    public static _System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11);
    }
    public static Dafny.TypeDescriptor<_System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11) {
      return new Dafny.TypeDescriptor<_System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>>(_System.Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default()));
    }
    public static _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      return new Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11);
    }
    public static _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> create____hMake12(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
  }

  public interface _ITuple13<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12);
  }
  public class Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> : _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public Tuple13(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
    }
    public _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12) {
      if (this is _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> dt) { return dt; }
      return new Tuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ")";
      return s;
    }
    public static _System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12);
    }
    public static Dafny.TypeDescriptor<_System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12) {
      return new Dafny.TypeDescriptor<_System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>>(_System.Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default()));
    }
    public static _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      return new Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12);
    }
    public static _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> create____hMake13(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
  }

  public interface _ITuple14<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13);
  }
  public class Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> : _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public Tuple14(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
    }
    public _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13) {
      if (this is _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> dt) { return dt; }
      return new Tuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ")";
      return s;
    }
    public static _System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13);
    }
    public static Dafny.TypeDescriptor<_System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13) {
      return new Dafny.TypeDescriptor<_System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>>(_System.Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default()));
    }
    public static _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      return new Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13);
    }
    public static _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> create____hMake14(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
  }

  public interface _ITuple15<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14);
  }
  public class Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> : _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public Tuple15(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
    }
    public _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14) {
      if (this is _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> dt) { return dt; }
      return new Tuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ")";
      return s;
    }
    public static _System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14);
    }
    public static Dafny.TypeDescriptor<_System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14) {
      return new Dafny.TypeDescriptor<_System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>>(_System.Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default()));
    }
    public static _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      return new Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14);
    }
    public static _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> create____hMake15(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
  }

  public interface _ITuple16<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15);
  }
  public class Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> : _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public Tuple16(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
    }
    public _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15) {
      if (this is _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> dt) { return dt; }
      return new Tuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ")";
      return s;
    }
    public static _System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15);
    }
    public static Dafny.TypeDescriptor<_System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15) {
      return new Dafny.TypeDescriptor<_System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>>(_System.Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default()));
    }
    public static _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      return new Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15);
    }
    public static _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> create____hMake16(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
  }

  public interface _ITuple17<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16);
  }
  public class Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> : _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public Tuple17(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
    }
    public _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16) {
      if (this is _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> dt) { return dt; }
      return new Tuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ")";
      return s;
    }
    public static _System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16);
    }
    public static Dafny.TypeDescriptor<_System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16) {
      return new Dafny.TypeDescriptor<_System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>>(_System.Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default()));
    }
    public static _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      return new Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16);
    }
    public static _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> create____hMake17(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
  }

  public interface _ITuple18<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17);
  }
  public class Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> : _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public Tuple18(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
    }
    public _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17) {
      if (this is _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> dt) { return dt; }
      return new Tuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ")";
      return s;
    }
    public static _System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17);
    }
    public static Dafny.TypeDescriptor<_System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17) {
      return new Dafny.TypeDescriptor<_System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>>(_System.Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default()));
    }
    public static _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      return new Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17);
    }
    public static _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> create____hMake18(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
  }

  public interface _ITuple19<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17, out T18> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    T18 dtor__18 { get; }
    _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18);
  }
  public class Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> : _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public readonly T18 __18;
    public Tuple19(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
      this.__18 = _18;
    }
    public _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18) {
      if (this is _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> dt) { return dt; }
      return new Tuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17), converter18(__18));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17) && object.Equals(this.__18, oth.__18);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__18));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__18);
      s += ")";
      return s;
    }
    public static _System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17, T18 _default_T18) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17, _default_T18);
    }
    public static Dafny.TypeDescriptor<_System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17, Dafny.TypeDescriptor<T18> _td_T18) {
      return new Dafny.TypeDescriptor<_System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>>(_System.Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default(), _td_T18.Default()));
    }
    public static _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      return new Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18);
    }
    public static _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> create____hMake19(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
    public T18 dtor__18 {
      get {
        return this.__18;
      }
    }
  }

  public interface _ITuple20<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17, out T18, out T19> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    T18 dtor__18 { get; }
    T19 dtor__19 { get; }
    _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18, Func<T19, __T19> converter19);
  }
  public class Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> : _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public readonly T18 __18;
    public readonly T19 __19;
    public Tuple20(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
      this.__18 = _18;
      this.__19 = _19;
    }
    public _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18, Func<T19, __T19> converter19) {
      if (this is _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> dt) { return dt; }
      return new Tuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17), converter18(__18), converter19(__19));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17) && object.Equals(this.__18, oth.__18) && object.Equals(this.__19, oth.__19);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__18));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__19));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__18);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__19);
      s += ")";
      return s;
    }
    public static _System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17, T18 _default_T18, T19 _default_T19) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17, _default_T18, _default_T19);
    }
    public static Dafny.TypeDescriptor<_System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17, Dafny.TypeDescriptor<T18> _td_T18, Dafny.TypeDescriptor<T19> _td_T19) {
      return new Dafny.TypeDescriptor<_System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>>(_System.Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default(), _td_T18.Default(), _td_T19.Default()));
    }
    public static _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      return new Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18, _19);
    }
    public static _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> create____hMake20(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18, _19);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
    public T18 dtor__18 {
      get {
        return this.__18;
      }
    }
    public T19 dtor__19 {
      get {
        return this.__19;
      }
    }
  }
} // end of namespace _System
namespace Dafny {
  internal class ArrayHelpers {
    public static T[] InitNewArray1<T>(T z, BigInteger size0) {
      int s0 = (int)size0;
      T[] a = new T[s0];
      for (int i0 = 0; i0 < s0; i0++) {
        a[i0] = z;
      }
      return a;
    }
  }
} // end of namespace Dafny
internal static class FuncExtensions {
  public static Func<UResult> DowncastClone<TResult, UResult>(this Func<TResult> F, Func<TResult, UResult> ResConv) {
    return () => ResConv(F());
  }
  public static Func<U, UResult> DowncastClone<T, TResult, U, UResult>(this Func<T, TResult> F, Func<U, T> ArgConv, Func<TResult, UResult> ResConv) {
    return arg => ResConv(F(ArgConv(arg)));
  }
  public static Func<U1, U2, UResult> DowncastClone<T1, T2, TResult, U1, U2, UResult>(this Func<T1, T2, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<TResult, UResult> ResConv) {
    return (arg1, arg2) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2)));
  }
  public static Func<U1, U2, U3, UResult> DowncastClone<T1, T2, T3, TResult, U1, U2, U3, UResult>(this Func<T1, T2, T3, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3)));
  }
}
// end of class FuncExtensions
namespace FastDocsTreap {


  public interface _IScoreLimit {
    bool is_Unbounded { get; }
    bool is_Bounded { get; }
    BigInteger dtor_score { get; }
    _IScoreLimit DowncastClone();
  }
  public abstract class ScoreLimit : _IScoreLimit {
    public ScoreLimit() {
    }
    private static readonly FastDocsTreap._IScoreLimit theDefault = create_Unbounded();
    public static FastDocsTreap._IScoreLimit Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<FastDocsTreap._IScoreLimit> _TYPE = new Dafny.TypeDescriptor<FastDocsTreap._IScoreLimit>(FastDocsTreap.ScoreLimit.Default());
    public static Dafny.TypeDescriptor<FastDocsTreap._IScoreLimit> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IScoreLimit create_Unbounded() {
      return new ScoreLimit_Unbounded();
    }
    public static _IScoreLimit create_Bounded(BigInteger score) {
      return new ScoreLimit_Bounded(score);
    }
    public bool is_Unbounded { get { return this is ScoreLimit_Unbounded; } }
    public bool is_Bounded { get { return this is ScoreLimit_Bounded; } }
    public BigInteger dtor_score {
      get {
        var d = this;
        return ((ScoreLimit_Bounded)d)._score;
      }
    }
    public abstract _IScoreLimit DowncastClone();
  }
  public class ScoreLimit_Unbounded : ScoreLimit {
    public ScoreLimit_Unbounded() : base() {
    }
    public override _IScoreLimit DowncastClone() {
      if (this is _IScoreLimit dt) { return dt; }
      return new ScoreLimit_Unbounded();
    }
    public override bool Equals(object other) {
      var oth = other as FastDocsTreap.ScoreLimit_Unbounded;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "FastDocsTreap.ScoreLimit.Unbounded";
      return s;
    }
  }
  public class ScoreLimit_Bounded : ScoreLimit {
    public readonly BigInteger _score;
    public ScoreLimit_Bounded(BigInteger score) : base() {
      this._score = score;
    }
    public override _IScoreLimit DowncastClone() {
      if (this is _IScoreLimit dt) { return dt; }
      return new ScoreLimit_Bounded(_score);
    }
    public override bool Equals(object other) {
      var oth = other as FastDocsTreap.ScoreLimit_Bounded;
      return oth != null && this._score == oth._score;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._score));
      return (int) hash;
    }
    public override string ToString() {
      string s = "FastDocsTreap.ScoreLimit.Bounded";
      s += "(";
      s += Dafny.Helpers.ToString(this._score);
      s += ")";
      return s;
    }
  }

  public interface _ITreeView {
    bool is_EmptyView { get; }
    bool is_ViewNode { get; }
    BigInteger dtor_viewScore { get; }
    BigInteger dtor_viewPriority { get; }
    Dafny.ISequence<BigInteger> dtor_viewIds { get; }
    BigInteger dtor_viewSize { get; }
    FastDocsTreap._ITreeView dtor_leftView { get; }
    FastDocsTreap._ITreeView dtor_rightView { get; }
    _ITreeView DowncastClone();
  }
  public abstract class TreeView : _ITreeView {
    public TreeView() {
    }
    private static readonly FastDocsTreap._ITreeView theDefault = create_EmptyView();
    public static FastDocsTreap._ITreeView Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<FastDocsTreap._ITreeView> _TYPE = new Dafny.TypeDescriptor<FastDocsTreap._ITreeView>(FastDocsTreap.TreeView.Default());
    public static Dafny.TypeDescriptor<FastDocsTreap._ITreeView> _TypeDescriptor() {
      return _TYPE;
    }
    public static _ITreeView create_EmptyView() {
      return new TreeView_EmptyView();
    }
    public static _ITreeView create_ViewNode(BigInteger viewScore, BigInteger viewPriority, Dafny.ISequence<BigInteger> viewIds, BigInteger viewSize, FastDocsTreap._ITreeView leftView, FastDocsTreap._ITreeView rightView) {
      return new TreeView_ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView);
    }
    public bool is_EmptyView { get { return this is TreeView_EmptyView; } }
    public bool is_ViewNode { get { return this is TreeView_ViewNode; } }
    public BigInteger dtor_viewScore {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._viewScore;
      }
    }
    public BigInteger dtor_viewPriority {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._viewPriority;
      }
    }
    public Dafny.ISequence<BigInteger> dtor_viewIds {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._viewIds;
      }
    }
    public BigInteger dtor_viewSize {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._viewSize;
      }
    }
    public FastDocsTreap._ITreeView dtor_leftView {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._leftView;
      }
    }
    public FastDocsTreap._ITreeView dtor_rightView {
      get {
        var d = this;
        return ((TreeView_ViewNode)d)._rightView;
      }
    }
    public abstract _ITreeView DowncastClone();
  }
  public class TreeView_EmptyView : TreeView {
    public TreeView_EmptyView() : base() {
    }
    public override _ITreeView DowncastClone() {
      if (this is _ITreeView dt) { return dt; }
      return new TreeView_EmptyView();
    }
    public override bool Equals(object other) {
      var oth = other as FastDocsTreap.TreeView_EmptyView;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "FastDocsTreap.TreeView.EmptyView";
      return s;
    }
  }
  public class TreeView_ViewNode : TreeView {
    public readonly BigInteger _viewScore;
    public readonly BigInteger _viewPriority;
    public readonly Dafny.ISequence<BigInteger> _viewIds;
    public readonly BigInteger _viewSize;
    public readonly FastDocsTreap._ITreeView _leftView;
    public readonly FastDocsTreap._ITreeView _rightView;
    public TreeView_ViewNode(BigInteger viewScore, BigInteger viewPriority, Dafny.ISequence<BigInteger> viewIds, BigInteger viewSize, FastDocsTreap._ITreeView leftView, FastDocsTreap._ITreeView rightView) : base() {
      this._viewScore = viewScore;
      this._viewPriority = viewPriority;
      this._viewIds = viewIds;
      this._viewSize = viewSize;
      this._leftView = leftView;
      this._rightView = rightView;
    }
    public override _ITreeView DowncastClone() {
      if (this is _ITreeView dt) { return dt; }
      return new TreeView_ViewNode(_viewScore, _viewPriority, _viewIds, _viewSize, _leftView, _rightView);
    }
    public override bool Equals(object other) {
      var oth = other as FastDocsTreap.TreeView_ViewNode;
      return oth != null && this._viewScore == oth._viewScore && this._viewPriority == oth._viewPriority && object.Equals(this._viewIds, oth._viewIds) && this._viewSize == oth._viewSize && object.Equals(this._leftView, oth._leftView) && object.Equals(this._rightView, oth._rightView);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._viewScore));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._viewPriority));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._viewIds));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._viewSize));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._leftView));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._rightView));
      return (int) hash;
    }
    public override string ToString() {
      string s = "FastDocsTreap.TreeView.ViewNode";
      s += "(";
      s += Dafny.Helpers.ToString(this._viewScore);
      s += ", ";
      s += Dafny.Helpers.ToString(this._viewPriority);
      s += ", ";
      s += Dafny.Helpers.ToString(this._viewIds);
      s += ", ";
      s += Dafny.Helpers.ToString(this._viewSize);
      s += ", ";
      s += Dafny.Helpers.ToString(this._leftView);
      s += ", ";
      s += Dafny.Helpers.ToString(this._rightView);
      s += ")";
      return s;
    }
  }

  public partial class DocNode {
    public DocNode() {
      this.score = BigInteger.Zero;
      this.priority = BigInteger.Zero;
      this.ids = new BigInteger[0];
      this.count = BigInteger.Zero;
      this.size = BigInteger.Zero;
      this.left = ((FastDocsTreap.DocNode)null);
      this.right = ((FastDocsTreap.DocNode)null);
    }
    public BigInteger score {get; set;}
    public BigInteger priority {get; set;}
    public BigInteger[] ids {get; set;}
    public BigInteger count {get; set;}
    public BigInteger size {get; set;}
    public FastDocsTreap.DocNode left {get; set;}
    public FastDocsTreap.DocNode right {get; set;}
    public void __ctor(BigInteger score, BigInteger id, BigInteger priority)
    {
      (this).score = score;
      (this).priority = priority;
      BigInteger[] _0_initialIds;
      BigInteger[] _nw0 = new BigInteger[Dafny.Helpers.ToIntChecked(new BigInteger(4), "array size exceeds memory limit")];
      _0_initialIds = _nw0;
      (_0_initialIds)[(int)((BigInteger.Zero))] = id;
      (this).ids = _0_initialIds;
      (this).count = BigInteger.One;
      (this).size = BigInteger.One;
      (this).left = (FastDocsTreap.DocNode)null;
      (this).right = (FastDocsTreap.DocNode)null;
    }
    public BigInteger LowerBound(BigInteger id)
    {
      BigInteger position = BigInteger.Zero;
      BigInteger _0_low;
      _0_low = BigInteger.Zero;
      BigInteger _1_high;
      _1_high = this.count;
      while ((_0_low) < (_1_high)) {
        BigInteger _2_mid;
        _2_mid = Dafny.Helpers.EuclideanDivision((_0_low) + (_1_high), new BigInteger(2));
        if (((this.ids)[(int)(_2_mid)]) < (id)) {
          _0_low = (_2_mid) + (BigInteger.One);
        } else {
          _1_high = _2_mid;
        }
      }
      position = _0_low;
      return position;
    }
    public void InsertId(BigInteger id)
    {
      BigInteger _0_position;
      BigInteger _out0;
      _out0 = (this).LowerBound(id);
      _0_position = _out0;
      if (((_0_position) < (this.count)) && (((this.ids)[(int)(_0_position)]) == (id))) {
        return ;
      }
      BigInteger[] _1_target;
      _1_target = this.ids;
      bool _2_grows;
      _2_grows = (this.count) == (new BigInteger((this.ids).Length));
      if (_2_grows) {
        BigInteger _3_activeCount;
        _3_activeCount = this.count;
        BigInteger[] _4_oldIds;
        _4_oldIds = this.ids;
        BigInteger[] _5_expanded;
        BigInteger[] _nw0 = new BigInteger[Dafny.Helpers.ToIntChecked((new BigInteger(2)) * (new BigInteger((_4_oldIds).Length)), "array size exceeds memory limit")];
        _5_expanded = _nw0;
        BigInteger _6_copyIndex;
        _6_copyIndex = BigInteger.Zero;
        while ((_6_copyIndex) < (_3_activeCount)) {
          (_5_expanded)[(int)((_6_copyIndex))] = (_4_oldIds)[(int)(_6_copyIndex)];
          _6_copyIndex = (_6_copyIndex) + (BigInteger.One);
        }
        (this).ids = _5_expanded;
        _1_target = _5_expanded;
      }
      BigInteger _7_index;
      _7_index = this.count;
      while ((_7_index) > (_0_position)) {
        (_1_target)[(int)((_7_index))] = (_1_target)[(int)((_7_index) - (BigInteger.One))];
        _7_index = (_7_index) - (BigInteger.One);
      }
      (_1_target)[(int)((_0_position))] = id;
      (this).ids = _1_target;
      (this).count = (this.count) + (BigInteger.One);
    }
    public void RemoveId(BigInteger id)
    {
      BigInteger _0_position;
      BigInteger _out0;
      _out0 = (this).LowerBound(id);
      _0_position = _out0;
      if (((_0_position) == (this.count)) || (((this.ids)[(int)(_0_position)]) != (id))) {
        return ;
      }
      BigInteger[] _1_target;
      _1_target = this.ids;
      BigInteger _2_index;
      _2_index = _0_position;
      while (((_2_index) + (BigInteger.One)) < (this.count)) {
        (_1_target)[(int)((_2_index))] = (_1_target)[(int)((_2_index) + (BigInteger.One))];
        _2_index = (_2_index) + (BigInteger.One);
      }
      (this).count = (this.count) - (BigInteger.One);
    }
  }

  public partial class DocsTreap {
    public DocsTreap() {
      this.root = ((FastDocsTreap.DocNode)null);
    }
    public FastDocsTreap.DocNode root {get; set;}
    public void __ctor()
    {
      (this).root = (FastDocsTreap.DocNode)null;
    }
    public BigInteger Size(FastDocsTreap.DocNode node) {
      if ((node) == (object) ((FastDocsTreap.DocNode)null)) {
        return BigInteger.Zero;
      } else {
        return node.size;
      }
    }
    public void Pull(FastDocsTreap.DocNode node)
    {
      (node).size = ((node.count) + ((this).Size(node.left))) + ((this).Size(node.right));
    }
    public void PullSynced(FastDocsTreap.DocNode node)
    {
      (this).Pull(node);
    }
    public FastDocsTreap.DocNode RotateRight(FastDocsTreap.DocNode node, FastDocsTreap._IScoreLimit lower, FastDocsTreap._IScoreLimit upper)
    {
      FastDocsTreap.DocNode root = default(FastDocsTreap.DocNode);
      FastDocsTreap.DocNode _0_pivot;
      _0_pivot = node.left;
      FastDocsTreap.DocNode _1_middle;
      _1_middle = _0_pivot.right;
      FastDocsTreap.DocNode _2_oldRight;
      _2_oldRight = node.right;
      FastDocsTreap.DocNode _3_oldLeft;
      _3_oldLeft = _0_pivot.left;
      (node).left = _1_middle;
      (_0_pivot).right = node;
      (this).Pull(node);
      (this).Pull(_0_pivot);
      root = _0_pivot;
      return root;
    }
    public FastDocsTreap.DocNode RotateLeft(FastDocsTreap.DocNode node, FastDocsTreap._IScoreLimit lower, FastDocsTreap._IScoreLimit upper)
    {
      FastDocsTreap.DocNode root = default(FastDocsTreap.DocNode);
      FastDocsTreap.DocNode _0_pivot;
      _0_pivot = node.right;
      FastDocsTreap.DocNode _1_middle;
      _1_middle = _0_pivot.left;
      FastDocsTreap.DocNode _2_oldLeft;
      _2_oldLeft = node.left;
      FastDocsTreap.DocNode _3_oldRight;
      _3_oldRight = _0_pivot.right;
      (node).right = _1_middle;
      (_0_pivot).left = node;
      (this).Pull(node);
      (this).Pull(_0_pivot);
      root = _0_pivot;
      return root;
    }
    public FastDocsTreap.DocNode InsertAt(FastDocsTreap.DocNode node, BigInteger score, BigInteger id, BigInteger priority, FastDocsTreap._IScoreLimit lower, FastDocsTreap._IScoreLimit upper)
    {
      FastDocsTreap.DocNode result = default(FastDocsTreap.DocNode);
      if ((node) == (object) ((FastDocsTreap.DocNode)null)) {
        FastDocsTreap.DocNode _nw0 = new FastDocsTreap.DocNode();
        _nw0.__ctor(score, id, priority);
        result = _nw0;
      } else {
        result = node;
        if ((score) == (node.score)) {
          FastDocsTreap.DocNode _0_oldLeftNode;
          _0_oldLeftNode = node.left;
          FastDocsTreap.DocNode _1_oldRightNode;
          _1_oldRightNode = node.right;
          (node).InsertId(id);
          (this).Pull(node);
        } else if ((score) < (node.score)) {
          FastDocsTreap.DocNode _2_oldRightNode;
          _2_oldRightNode = node.right;
          FastDocsTreap.DocNode _3_oldLeftNode;
          _3_oldLeftNode = node.left;
          FastDocsTreap.DocNode _4_insertedLeft;
          FastDocsTreap.DocNode _out0;
          _out0 = (this).InsertAt(_3_oldLeftNode, score, id, priority, lower, FastDocsTreap.ScoreLimit.create_Bounded(node.score));
          _4_insertedLeft = _out0;
          (node).left = _4_insertedLeft;
          (this).Pull(node);
          if ((node.left.priority) > (node.priority)) {
            FastDocsTreap.DocNode _out1;
            _out1 = (this).RotateRight(node, lower, upper);
            result = _out1;
          } else {
          }
        } else {
          FastDocsTreap.DocNode _5_oldLeftNode;
          _5_oldLeftNode = node.left;
          FastDocsTreap.DocNode _6_oldRightNode;
          _6_oldRightNode = node.right;
          FastDocsTreap.DocNode _7_insertedRight;
          FastDocsTreap.DocNode _out2;
          _out2 = (this).InsertAt(_6_oldRightNode, score, id, priority, FastDocsTreap.ScoreLimit.create_Bounded(node.score), upper);
          _7_insertedRight = _out2;
          (node).right = _7_insertedRight;
          (this).Pull(node);
          if ((node.right.priority) > (node.priority)) {
            FastDocsTreap.DocNode _out3;
            _out3 = (this).RotateLeft(node, lower, upper);
            result = _out3;
          } else {
          }
        }
      }
      return result;
    }
    public void Add(BigInteger score, BigInteger id)
    {
      BigInteger _0_priority;
      _0_priority = Dafny.Helpers.EuclideanModulus((((score) + (BigInteger.One)) * (new BigInteger(1103515245))) + (((id) + (BigInteger.One)) * (new BigInteger(12345))), new BigInteger(2147483647));
      FastDocsTreap.DocNode _out0;
      _out0 = (this).InsertAt(this.root, score, id, _0_priority, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded());
      (this).root = _out0;
    }
    public FastDocsTreap.DocNode Merge(FastDocsTreap.DocNode left, FastDocsTreap.DocNode right)
    {
      FastDocsTreap.DocNode result = ((FastDocsTreap.DocNode)null);
      if ((left) == (object) ((FastDocsTreap.DocNode)null)) {
        result = right;
      } else if ((right) == (object) ((FastDocsTreap.DocNode)null)) {
        result = left;
      } else if ((left.priority) > (right.priority)) {
        FastDocsTreap.DocNode _out0;
        _out0 = (this).Merge(left.right, right);
        (left).right = _out0;
        (this).Pull(left);
        result = left;
      } else {
        FastDocsTreap.DocNode _out1;
        _out1 = (this).Merge(left, right.left);
        (right).left = _out1;
        (this).Pull(right);
        result = right;
      }
      return result;
    }
    public FastDocsTreap.DocNode RemoveAt(FastDocsTreap.DocNode node, BigInteger score, BigInteger id)
    {
      FastDocsTreap.DocNode result = ((FastDocsTreap.DocNode)null);
      if ((node) == (object) ((FastDocsTreap.DocNode)null)) {
        result = (FastDocsTreap.DocNode)null;
        return result;
      }
      if ((score) < (node.score)) {
        FastDocsTreap.DocNode _out0;
        _out0 = (this).RemoveAt(node.left, score, id);
        (node).left = _out0;
      } else if ((score) > (node.score)) {
        FastDocsTreap.DocNode _out1;
        _out1 = (this).RemoveAt(node.right, score, id);
        (node).right = _out1;
      } else {
        (node).RemoveId(id);
        if ((node.count).Sign == 0) {
          FastDocsTreap.DocNode _out2;
          _out2 = (this).Merge(node.left, node.right);
          result = _out2;
          return result;
        }
      }
      (this).Pull(node);
      result = node;
      return result;
    }
    public void Remove(BigInteger score, BigInteger id)
    {
      FastDocsTreap.DocNode _out0;
      _out0 = (this).RemoveAt(this.root, score, id);
      (this).root = _out0;
    }
    public BigInteger Rank(BigInteger score, bool hasId, BigInteger id)
    {
      BigInteger rank = BigInteger.Zero;
      FastDocsTreap.DocNode _0_node;
      _0_node = this.root;
      rank = BigInteger.Zero;
      while ((_0_node) != (object) ((FastDocsTreap.DocNode)null)) {
        if ((score) < (_0_node.score)) {
          _0_node = _0_node.left;
        } else if ((score) > (_0_node.score)) {
          rank = ((rank) + ((this).Size(_0_node.left))) + (_0_node.count);
          _0_node = _0_node.right;
        } else {
          rank = (rank) + ((this).Size(_0_node.left));
          if (hasId) {
            BigInteger _1_position;
            BigInteger _out0;
            _out0 = (_0_node).LowerBound(id);
            _1_position = _out0;
            rank = (rank) + (_1_position);
          }
          return rank;
        }
      }
      return rank;
    }
    public BigInteger CountAtMost(BigInteger score)
    {
      BigInteger count = BigInteger.Zero;
      FastDocsTreap.DocNode _0_node;
      _0_node = this.root;
      count = BigInteger.Zero;
      while ((_0_node) != (object) ((FastDocsTreap.DocNode)null)) {
        if ((score) < (_0_node.score)) {
          _0_node = _0_node.left;
        } else {
          count = ((count) + ((this).Size(_0_node.left))) + (_0_node.count);
          _0_node = _0_node.right;
        }
      }
      return count;
    }
    public BigInteger CollectInto(FastDocsTreap.DocNode node, BigInteger minScore, BigInteger maxScore, BigInteger[] output, BigInteger used)
    {
      BigInteger next = BigInteger.Zero;
      next = used;
      if (((node) == (object) ((FastDocsTreap.DocNode)null)) || ((next) == (new BigInteger((output).Length)))) {
        return next;
      }
      if ((minScore) < (node.score)) {
        BigInteger _out0;
        _out0 = (this).CollectInto(node.left, minScore, maxScore, output, next);
        next = _out0;
      }
      if (((minScore) <= (node.score)) && ((node.score) <= (maxScore))) {
        BigInteger _0_index;
        _0_index = BigInteger.Zero;
        while (((_0_index) < (node.count)) && ((next) < (new BigInteger((output).Length)))) {
          (output)[(int)((next))] = (node.ids)[(int)(_0_index)];
          next = (next) + (BigInteger.One);
          _0_index = (_0_index) + (BigInteger.One);
        }
      }
      if (((node.score) < (maxScore)) && ((next) < (new BigInteger((output).Length)))) {
        BigInteger _out1;
        _out1 = (this).CollectInto(node.right, minScore, maxScore, output, next);
        next = _out1;
      }
      return next;
    }
    public Dafny.ISequence<BigInteger> CollectRange(BigInteger minScore, BigInteger maxScore, BigInteger limit)
    {
      Dafny.ISequence<BigInteger> ids = Dafny.Sequence<BigInteger>.Empty;
      BigInteger[] _0_output;
      BigInteger[] _nw0 = new BigInteger[Dafny.Helpers.ToIntChecked(limit, "array size exceeds memory limit")];
      _0_output = _nw0;
      BigInteger _1_used;
      BigInteger _out0;
      _out0 = (this).CollectInto(this.root, minScore, maxScore, _0_output, BigInteger.Zero);
      _1_used = _out0;
      ids = Dafny.Helpers.SeqFromArray(_0_output).Take(_1_used);
      return ids;
    }
    public void GetAtRank(BigInteger rank, out bool found, out BigInteger score, out BigInteger id)
    {
      found = false;
      score = BigInteger.Zero;
      id = BigInteger.Zero;
      FastDocsTreap.DocNode _0_node;
      _0_node = this.root;
      BigInteger _1_remaining;
      _1_remaining = rank;
      bool _rhs0 = false;
      BigInteger _rhs1 = BigInteger.Zero;
      BigInteger _rhs2 = BigInteger.Zero;
      found = _rhs0;
      score = _rhs1;
      id = _rhs2;
      while ((_0_node) != (object) ((FastDocsTreap.DocNode)null)) {
        BigInteger _2_leftSize;
        _2_leftSize = (this).Size(_0_node.left);
        if ((_1_remaining) < (_2_leftSize)) {
          _0_node = _0_node.left;
        } else if ((_1_remaining) < ((_2_leftSize) + (_0_node.count))) {
          bool _rhs3 = true;
          BigInteger _rhs4 = _0_node.score;
          BigInteger _rhs5 = (_0_node.ids)[(int)((_1_remaining) - (_2_leftSize))];
          found = _rhs3;
          score = _rhs4;
          id = _rhs5;
          return ;
        } else {
          _1_remaining = ((_1_remaining) - (_2_leftSize)) - (_0_node.count);
          _0_node = _0_node.right;
        }
      }
    }
  }
} // end of namespace FastDocsTreap
namespace FastDocsTreapSmoke {

  public partial class __default {
    public static void VerifyBucketLifecycle(FastDocsTreap.DocNode bucket)
    {
      (bucket).InsertId(BigInteger.One);
      (bucket).InsertId(new BigInteger(2));
      (bucket).InsertId(new BigInteger(3));
      (bucket).InsertId(new BigInteger(4));
      (bucket).InsertId(new BigInteger(5));
      (bucket).RemoveId(new BigInteger(3));
      (bucket).RemoveId(new BigInteger(99));
    }
    public static FastDocsTreap.DocNode VerifyRemovalComposition(FastDocsTreap.DocsTreap tree, FastDocsTreap.DocNode node, BigInteger score, BigInteger id)
    {
      FastDocsTreap.DocNode result = ((FastDocsTreap.DocNode)null);
      FastDocsTreap.DocNode _0_first;
      FastDocsTreap.DocNode _out0;
      _out0 = (tree).RemoveAt(node, score, id);
      _0_first = _out0;
      FastDocsTreap.DocNode _out1;
      _out1 = (tree).RemoveAt(_0_first, score, id);
      result = _out1;
      return result;
    }
    public static void CheckTree(FastDocsTreap.DocNode node, FastDocsTreap._IScoreLimit lower, FastDocsTreap._IScoreLimit upper, BigInteger depth)
    {
      if (!((depth) < (new BigInteger(64)))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(51,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      if ((node) != (object) ((FastDocsTreap.DocNode)null)) {
        if (!(((node.count).Sign == 1) && ((node.count) <= (new BigInteger((node.ids).Length))))) {
          throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(53,6): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        FastDocsTreap._IScoreLimit _source0 = lower;
        {
          if (_source0.is_Unbounded) {
            goto after_match0;
          }
        }
        {
          BigInteger _0_bound = _source0.dtor_score;
          if (!((_0_bound) < (node.score))) {
            throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(56,31): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        }
      after_match0: ;
        FastDocsTreap._IScoreLimit _source1 = upper;
        {
          if (_source1.is_Unbounded) {
            goto after_match1;
          }
        }
        {
          BigInteger _1_bound = _source1.dtor_score;
          if (!((node.score) < (_1_bound))) {
            throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(60,31): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        }
      after_match1: ;
        BigInteger _2_index;
        _2_index = BigInteger.One;
        while ((_2_index) < (node.count)) {
          if (!(((node.ids)[(int)((_2_index) - (BigInteger.One))]) < ((node.ids)[(int)(_2_index)]))) {
            throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(64,8): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
          _2_index = (_2_index) + (BigInteger.One);
        }
        if (!((node.size) == (((node.count) + ((((node.left) == (object) ((FastDocsTreap.DocNode)null)) ? (BigInteger.Zero) : (node.left.size)))) + ((((node.right) == (object) ((FastDocsTreap.DocNode)null)) ? (BigInteger.Zero) : (node.right.size)))))) {
          throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(67,6): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        if ((node.left) != (object) ((FastDocsTreap.DocNode)null)) {
          if (!((node.left.priority) <= (node.priority))) {
            throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(71,8): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        }
        if ((node.right) != (object) ((FastDocsTreap.DocNode)null)) {
          if (!((node.right.priority) <= (node.priority))) {
            throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(74,8): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
        }
        FastDocsTreapSmoke.__default.CheckTree(node.left, lower, FastDocsTreap.ScoreLimit.create_Bounded(node.score), (depth) + (BigInteger.One));
        FastDocsTreapSmoke.__default.CheckTree(node.right, FastDocsTreap.ScoreLimit.create_Bounded(node.score), upper, (depth) + (BigInteger.One));
      }
    }
    public static void CheckHeapPreconditionGap()
    {
      FastDocsTreap.DocsTreap _0_tree;
      FastDocsTreap.DocsTreap _nw0 = new FastDocsTreap.DocsTreap();
      _nw0.__ctor();
      _0_tree = _nw0;
      FastDocsTreap.DocNode _1_root;
      FastDocsTreap.DocNode _nw1 = new FastDocsTreap.DocNode();
      _nw1.__ctor(new BigInteger(10), BigInteger.One, BigInteger.Zero);
      _1_root = _nw1;
      FastDocsTreap.DocNode _2_left;
      FastDocsTreap.DocNode _nw2 = new FastDocsTreap.DocNode();
      _nw2.__ctor(new BigInteger(5), new BigInteger(2), BigInteger.One);
      _2_left = _nw2;
      (_1_root).left = _2_left;
      (_0_tree).Pull(_1_root);
      FastDocsTreap.DocNode _3_result;
      FastDocsTreap.DocNode _out0;
      _out0 = (_0_tree).InsertAt(_1_root, new BigInteger(11), new BigInteger(3), BigInteger.Zero, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded());
      _3_result = _out0;
      if (!(((_3_result.left) != (object) ((FastDocsTreap.DocNode)null)) && ((_3_result.left.priority) > (_3_result.priority)))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(89,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
    }
    public static void _Main(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> __noArgsParameter)
    {
      FastDocsTreap.DocNode _0_bucket;
      FastDocsTreap.DocNode _nw0 = new FastDocsTreap.DocNode();
      _nw0.__ctor(new BigInteger(10), new BigInteger(3), BigInteger.Zero);
      _0_bucket = _nw0;
      FastDocsTreapSmoke.__default.VerifyBucketLifecycle(_0_bucket);
      FastDocsTreap.DocsTreap _1_tree;
      FastDocsTreap.DocsTreap _nw1 = new FastDocsTreap.DocsTreap();
      _nw1.__ctor();
      _1_tree = _nw1;
      FastDocsTreapSmoke.__default.CheckHeapPreconditionGap();
      (_1_tree).Add(new BigInteger(20), new BigInteger(7));
      (_1_tree).Add(new BigInteger(10), new BigInteger(4));
      (_1_tree).Add(new BigInteger(10), new BigInteger(2));
      FastDocsTreapSmoke.__default.CheckTree(_1_tree.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
      (_1_tree).Add(new BigInteger(30), new BigInteger(8));
      (_1_tree).Add(new BigInteger(10), new BigInteger(4));
      (_1_tree).Add(new BigInteger(10), BigInteger.One);
      (_1_tree).Add(new BigInteger(10), new BigInteger(3));
      (_1_tree).Add(new BigInteger(10), new BigInteger(5));
      FastDocsTreapSmoke.__default.CheckTree(_1_tree.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
      Dafny.ISequence<BigInteger> _2_ids;
      Dafny.ISequence<BigInteger> _out0;
      _out0 = (_1_tree).CollectRange(new BigInteger(10), new BigInteger(20), new BigInteger(3));
      _2_ids = _out0;
      if (!((_2_ids).Equals(Dafny.Sequence<BigInteger>.FromElements(BigInteger.One, new BigInteger(2), new BigInteger(3))))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(108,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      BigInteger _3_count;
      BigInteger _out1;
      _out1 = (_1_tree).CountAtMost(new BigInteger(10));
      _3_count = _out1;
      if (!((_3_count) == (new BigInteger(5)))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(110,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      (_1_tree).Remove(new BigInteger(10), BigInteger.One);
      (_1_tree).Remove(new BigInteger(10), new BigInteger(3));
      (_1_tree).Remove(new BigInteger(10), new BigInteger(5));
      FastDocsTreapSmoke.__default.CheckTree(_1_tree.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
      BigInteger _4_rank;
      BigInteger _out2;
      _out2 = (_1_tree).Rank(new BigInteger(10), true, new BigInteger(4));
      _4_rank = _out2;
      if (!((_4_rank) == (BigInteger.One))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(116,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      bool _5_found;
      BigInteger _6_score;
      BigInteger _7_id;
      bool _out3;
      BigInteger _out4;
      BigInteger _out5;
      (_1_tree).GetAtRank(BigInteger.One, out _out3, out _out4, out _out5);
      _5_found = _out3;
      _6_score = _out4;
      _7_id = _out5;
      if (!(((_5_found) && ((_6_score) == (new BigInteger(10)))) && ((_7_id) == (new BigInteger(4))))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(118,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      (_1_tree).Remove(new BigInteger(10), new BigInteger(2));
      (_1_tree).Remove(new BigInteger(30), new BigInteger(8));
      (_1_tree).Remove(new BigInteger(10), new BigInteger(99));
      FastDocsTreapSmoke.__default.CheckTree(_1_tree.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
      BigInteger _out6;
      _out6 = (_1_tree).Rank(new BigInteger(20), false, BigInteger.Zero);
      _4_rank = _out6;
      if (!((_4_rank) == (BigInteger.One))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(124,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      bool _out7;
      BigInteger _out8;
      BigInteger _out9;
      (_1_tree).GetAtRank(BigInteger.One, out _out7, out _out8, out _out9);
      _5_found = _out7;
      _6_score = _out8;
      _7_id = _out9;
      if (!(((_5_found) && ((_6_score) == (new BigInteger(20)))) && ((_7_id) == (new BigInteger(7))))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(126,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      bool _out10;
      BigInteger _out11;
      BigInteger _out12;
      (_1_tree).GetAtRank(new BigInteger(2), out _out10, out _out11, out _out12);
      _5_found = _out10;
      _6_score = _out11;
      _7_id = _out12;
      if (!(!(_5_found))) {
        throw new Dafny.HaltException("specs/dafny-fast/DocsTreapSmoke.dfy(128,4): " + Dafny.Sequence<Dafny.Rune>.UnicodeFromString("expectation violation").ToVerbatimString(false));}
      FastDocsTreap.DocsTreap _8_stress;
      FastDocsTreap.DocsTreap _nw2 = new FastDocsTreap.DocsTreap();
      _nw2.__ctor();
      _8_stress = _nw2;
      BigInteger _9_index;
      _9_index = BigInteger.Zero;
      while ((_9_index) < (new BigInteger(32))) {
        (_8_stress).Add(_9_index, _9_index);
        FastDocsTreapSmoke.__default.CheckTree(_8_stress.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
        _9_index = (_9_index) + (BigInteger.One);
      }
      _9_index = new BigInteger(31);
      while ((_9_index).Sign != -1) {
        (_8_stress).Add(_9_index, (_9_index) + (new BigInteger(100)));
        FastDocsTreapSmoke.__default.CheckTree(_8_stress.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
        _9_index = (_9_index) - (BigInteger.One);
      }
      _9_index = BigInteger.Zero;
      while ((_9_index) < (new BigInteger(32))) {
        (_8_stress).Remove(_9_index, _9_index);
        FastDocsTreapSmoke.__default.CheckTree(_8_stress.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
        _9_index = (_9_index) + (new BigInteger(2));
      }
      _9_index = new BigInteger(31);
      while ((_9_index).Sign != -1) {
        (_8_stress).Remove(_9_index, (_9_index) + (new BigInteger(100)));
        FastDocsTreapSmoke.__default.CheckTree(_8_stress.root, FastDocsTreap.ScoreLimit.create_Unbounded(), FastDocsTreap.ScoreLimit.create_Unbounded(), BigInteger.Zero);
        _9_index = (_9_index) - (BigInteger.One);
      }
      Dafny.Helpers.Print((Dafny.Sequence<Dafny.Rune>.UnicodeFromString("docs treap smoke passed\n")).ToVerbatimString(false));
    }
  }
} // end of namespace FastDocsTreapSmoke
namespace _module {

} // end of namespace _module
class __CallToMain {
  public static void Main(string[] args) {
    Dafny.Helpers.WithHaltHandling(() => FastDocsTreapSmoke.__default._Main(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.UnicodeFromMainArguments(args)));
  }
}
