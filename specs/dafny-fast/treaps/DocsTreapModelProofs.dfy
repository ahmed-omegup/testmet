include "DocsTreapModel.dfy"

module FastDocsTreapModelProofs refines FastDocsTreapModel {
  lemma ViewEntriesSorted(view: TreeView)
    requires ViewBST(view) && ViewBucketsSorted(view)
    ensures EntriesSorted(ViewEntries(view))
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewBSTNodeChildren(score, 0, ids, 0, left, right);
      reveal ViewBucketsSorted();
      ViewEntriesSorted(left);
      ViewEntriesSorted(right);
      BucketEntriesSorted(score, ids);
      ViewEntriesScoresLess(left, score);
      ViewEntriesScoresGreater(right, score);
      BucketEntriesLength(score, ids);
      ViewEntriesLength(left);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(score, ids);
      var rightEntries := ViewEntries(right);
      assert EntriesBefore(leftEntries, bucket) by {
        forall i, j | 0 <= i < |leftEntries| && 0 <= j < |bucket|
          ensures EntryLess(leftEntries[i], bucket[j])
        {
          BucketEntriesAt(score, ids, j);
          assert leftEntries[i].0 < score;
        }
      }
      EntriesSortedAppend(leftEntries, bucket);
      var prefix := leftEntries + bucket;
      assert EntriesScoresAtMost(prefix, score) by {
        forall index | 0 <= index < |prefix|
          ensures prefix[index].0 <= score
        {
          if index < |leftEntries| {
            assert leftEntries[index].0 < score;
          } else {
            BucketEntriesAt(score, ids, index - |leftEntries|);
          }
        }
      }
      assert EntriesBefore(prefix, rightEntries) by {
        forall i, j | 0 <= i < |prefix| && 0 <= j < |rightEntries|
          ensures EntryLess(prefix[i], rightEntries[j])
        {
          if i < |leftEntries| {
            assert prefix[i] == leftEntries[i];
            assert leftEntries[i].0 < score;
          } else {
            assert prefix[i] == bucket[i - |leftEntries|];
            BucketEntriesAt(score, ids, i - |leftEntries|);
            assert prefix[i].0 == score;
          }
          assert score < rightEntries[j].0;
        }
      }
      EntriesSortedAppend(prefix, rightEntries);
  }

  lemma ViewSelectEntries(view: TreeView, rank: nat)
    requires rank < ViewSize(view)
    requires rank < |ViewEntries(view)|
    ensures ViewSelect(view, rank) ==
      Selected(ViewEntries(view)[rank].0, ViewEntries(view)[rank].1)
    decreases view
  {
    ViewEntriesLength(view);
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewEntriesLength(left);
      BucketEntriesLength(score, ids);
      if rank < ViewSize(left) {
        ViewSelectEntries(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        BucketEntriesAt(score, ids, rank - ViewSize(left));
      } else {
        ViewSelectEntries(right, rank - ViewSize(left) - |ids|);
      }
  }

  ghost function ViewRank(view: TreeView, score: int, hasId: bool, id: int): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if score < nodeScore then
        ViewRank(left, score, hasId, id)
      else if score > nodeScore then
        ViewSize(left) + |ids| + ViewRank(right, score, hasId, id)
      else
        ViewSize(left) + EntriesBeforeRank(BucketEntries(score, ids), score, hasId, id)
  }

  lemma ViewRankEntries(view: TreeView, score: int, hasId: bool, id: int)
    requires ViewBST(view) && ViewBucketsSorted(view)
    ensures ViewRank(view, score, hasId, id) ==
      EntriesBeforeRank(ViewEntries(view), score, hasId, id)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewBSTNodeChildren(nodeScore, 0, ids, 0, left, right);
      reveal ViewBucketsSorted();
      ViewRankEntries(left, score, hasId, id);
      ViewRankEntries(right, score, hasId, id);
      ViewEntriesLength(left);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(nodeScore, ids);
      var rightEntries := ViewEntries(right);
      EntriesBeforeRankAppend(leftEntries, bucket, score, hasId, id);
      EntriesBeforeRankAppend(leftEntries + bucket, rightEntries, score, hasId, id);
      if score < nodeScore {
        ViewEntriesScoresGreater(right, nodeScore);
        BucketEntriesScoresGreater(nodeScore, ids, score);
        EntriesBeforeRankNone(bucket, score, hasId, id);
        EntriesBeforeRankNone(rightEntries, score, hasId, id);
        assert ViewRank(view, score, hasId, id) == ViewRank(left, score, hasId, id);
      } else if score > nodeScore {
        ViewEntriesScoresLess(left, nodeScore);
        BucketEntriesScoresLess(nodeScore, ids, score);
        assert (forall index :: 0 <= index < |leftEntries| ==>
          EntryBeforeRank(leftEntries[index], score, hasId, id)) by {
          forall index | 0 <= index < |leftEntries|
            ensures EntryBeforeRank(leftEntries[index], score, hasId, id)
          {
            assert leftEntries[index].0 < nodeScore;
            assert nodeScore < score;
          }
        }
        EntriesBeforeRankAll(leftEntries, score, hasId, id);
        assert (forall index :: 0 <= index < |bucket| ==>
          EntryBeforeRank(bucket[index], score, hasId, id)) by {
          forall index | 0 <= index < |bucket|
            ensures EntryBeforeRank(bucket[index], score, hasId, id)
          {
            BucketEntriesAt(nodeScore, ids, index);
            assert nodeScore < score;
          }
        }
        EntriesBeforeRankAll(bucket, score, hasId, id);
        assert ViewRank(view, score, hasId, id) ==
          ViewSize(left) + |ids| + ViewRank(right, score, hasId, id);
      } else {
        ViewEntriesScoresLess(left, nodeScore);
        ViewEntriesScoresGreater(right, nodeScore);
        EntriesBeforeRankAll(leftEntries, score, hasId, id);
        EntriesBeforeRankNone(rightEntries, score, hasId, id);
        if !hasId {
          assert (forall index :: 0 <= index < |bucket| ==>
            !EntryBeforeRank(bucket[index], score, hasId, id)) by {
            forall index | 0 <= index < |bucket|
              ensures !EntryBeforeRank(bucket[index], score, hasId, id)
            {
              BucketEntriesAt(nodeScore, ids, index);
            }
          }
          EntriesBeforeRankNone(bucket, score, hasId, id);
        }
        assert ViewRank(view, score, hasId, id) ==
          ViewSize(left) + EntriesBeforeRank(bucket, score, hasId, id);
      }
  }

  ghost function ViewCountAtMost(view: TreeView, score: int): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if score < nodeScore then
        ViewCountAtMost(left, score)
      else
        ViewSize(left) + |ids| + ViewCountAtMost(right, score)
  }

  lemma ViewCountAtMostEntries(view: TreeView, score: int)
    requires ViewBST(view)
    ensures ViewCountAtMost(view, score) == EntriesAtMost(ViewEntries(view), score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewBSTNodeChildren(nodeScore, 0, ids, 0, left, right);
      ViewCountAtMostEntries(left, score);
      ViewCountAtMostEntries(right, score);
      ViewEntriesLength(left);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(nodeScore, ids);
      var rightEntries := ViewEntries(right);
      EntriesAtMostAppend(leftEntries, bucket, score);
      EntriesAtMostAppend(leftEntries + bucket, rightEntries, score);
      if score < nodeScore {
        ViewEntriesScoresGreater(right, nodeScore);
        BucketEntriesScoresGreater(nodeScore, ids, score);
        assert EntriesScoresGreater(bucket, score);
        assert EntriesScoresGreater(rightEntries, score);
        EntriesAtMostNone(bucket, score);
        EntriesAtMostNone(rightEntries, score);
        assert ViewCountAtMost(view, score) == ViewCountAtMost(left, score);
      } else {
        ViewEntriesScoresLess(left, nodeScore);
        assert EntriesScoresAtMost(leftEntries, score) by {
          forall index | 0 <= index < |leftEntries|
            ensures leftEntries[index].0 <= score
          {
            assert leftEntries[index].0 < nodeScore;
            assert nodeScore <= score;
          }
        }
        assert EntriesScoresAtMost(bucket, score) by {
          forall index | 0 <= index < |bucket|
            ensures bucket[index].0 <= score
          {
            BucketEntriesAt(nodeScore, ids, index);
            assert nodeScore <= score;
          }
        }
        EntriesAtMostAll(leftEntries, score);
        EntriesAtMostAll(bucket, score);
        assert ViewCountAtMost(view, score) ==
          ViewSize(left) + |ids| + ViewCountAtMost(right, score);
      }
  }

  ghost function ViewSelect(view: TreeView, rank: nat): Selection
    decreases view
  {
    match view
    case EmptyView => NoSelection
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if rank < ViewSize(left) then
        ViewSelect(left, rank)
      else if rank < ViewSize(left) + |ids| then
        Selected(nodeScore, ids[rank - ViewSize(left)])
      else
        ViewSelect(right, rank - ViewSize(left) - |ids|)
  }

  lemma ViewSelectBound(view: TreeView, rank: nat)
    ensures (ViewSelect(view, rank) != NoSelection) <==> rank < ViewSize(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, ids, _, left, right) =>
      if rank < ViewSize(left) {
        ViewSelectBound(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        assert ViewSelect(view, rank) != NoSelection;
        assert rank < ViewSize(view);
      } else {
        var remainder := rank - ViewSize(left) - |ids|;
        assert rank >= ViewSize(left) + |ids|;
        ViewSelectBound(right, remainder);
      }
  }

  lemma ViewSelectPairs(view: TreeView, rank: nat)
    ensures forall score: int, id: int ::
      ViewSelect(view, rank) == Selected(score, id) ==> (score, id) in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if rank < ViewSize(left) {
        ViewSelectPairs(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        assert ViewSelect(view, rank) == Selected(nodeScore, ids[rank - ViewSize(left)]);
        assert (nodeScore, ids[rank - ViewSize(left)]) in ViewPairs(view);
      } else {
        var remainder := rank - ViewSize(left) - |ids|;
        ViewSelectPairs(right, remainder);
      }
  }

  ghost function ViewNodeCount(view: TreeView): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(_, _, _, _, left, right) => 1 + ViewNodeCount(left) + ViewNodeCount(right)
  }

  lemma ViewLessExcludes(view: TreeView, bound: int, score: int, id: int)
    requires ViewAllLess(view, bound) && score >= bound
    ensures (score, id) !in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, _, _, left, right) =>
      ViewLessExcludes(left, bound, score, id);
      ViewLessExcludes(right, bound, score, id);
  }

  lemma ViewGreaterExcludes(view: TreeView, bound: int, score: int, id: int)
    requires ViewAllGreater(view, bound) && score <= bound
    ensures (score, id) !in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, _, _, left, right) =>
      ViewGreaterExcludes(left, bound, score, id);
      ViewGreaterExcludes(right, bound, score, id);
  }

  lemma ViewAllLessChildren(view: TreeView, bound: int)
    requires ViewAllLess(view, bound)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewAllLess(left, bound) && ViewAllLess(right, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllLess();
      assert ViewAllLess(left, bound) && ViewAllLess(right, bound);
      ViewAllLessChildren(left, bound);
      ViewAllLessChildren(right, bound);
  }

  lemma ViewAllGreaterChildren(view: TreeView, bound: int)
    requires ViewAllGreater(view, bound)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewAllGreater(left, bound) && ViewAllGreater(right, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllGreater();
      assert ViewAllGreater(left, bound) && ViewAllGreater(right, bound);
      ViewAllGreaterChildren(left, bound);
      ViewAllGreaterChildren(right, bound);
  }

  lemma ViewShapeImpliesAllLess(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, bound: int)
    requires ViewShape(view, lower, Bounded(bound))
    ensures ViewAllLess(view, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert score < bound;
      ScoreUpperRelaxed(score, bound);
      ViewShapeRelaxUpper(left, lower, Bounded(score), Bounded(bound));
      ViewShapeImpliesAllLess(left, lower, Bounded(score), bound);
      ViewShapeImpliesAllLess(right, Bounded(score), Bounded(bound), bound);
  }

  lemma ViewShapeImpliesAllGreater(view: TreeView, lower: int, lowerLimit: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, Bounded(lower), upper)
    ensures ViewAllGreater(view, lower)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert lower < score;
      ScoreLowerRelaxed(lower, score);
      ViewShapeRelaxLower(right, Bounded(score), upper, Bounded(lower));
      ViewShapeImpliesAllGreater(left, lower, Bounded(lower), Bounded(score));
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma ViewShapeImpliesBST(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures ViewBST(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      ViewShapeChildren(view, lower, upper);
      ViewShapeImpliesBST(left, lower, Bounded(score));
      ViewShapeImpliesBST(right, Bounded(score), upper);
      ViewShapeImpliesAllLess(left, lower, Bounded(score), score);
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma ViewBSTChildren(view: TreeView)
    requires ViewBST(view)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewBST(left) && ViewBST(right) &&
        ViewAllLess(left, score) && ViewAllGreater(right, score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewBST();
      assert ViewBST(left) && ViewBST(right);
      ViewBSTChildren(left);
      ViewBSTChildren(right);
  }

  lemma ViewAllGreaterRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllGreater(view, oldBound)
    requires newBound <= oldBound
    ensures ViewAllGreater(view, newBound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert newBound < score;
      ViewAllGreaterRelax(left, oldBound, newBound);
      ViewAllGreaterRelax(right, oldBound, newBound);
  }

  lemma ViewAllLessRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllLess(view, oldBound)
    requires oldBound <= newBound
    ensures ViewAllLess(view, newBound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert score < newBound;
      ViewAllLessRelax(left, oldBound, newBound);
      ViewAllLessRelax(right, oldBound, newBound);
  }

  ghost predicate LowerRelaxed(original: ScoreLimit, relaxed: ScoreLimit) {
    match original
    case Unbounded => relaxed.Unbounded?
    case Bounded(bound) => relaxed.Unbounded? || (relaxed.Bounded? && relaxed.score <= bound)
  }

  ghost predicate UpperRelaxed(original: ScoreLimit, relaxed: ScoreLimit) {
    match original
    case Unbounded => relaxed.Unbounded?
    case Bounded(bound) => relaxed.Unbounded? || (relaxed.Bounded? && bound <= relaxed.score)
  }

  lemma SplitLowerRelaxed(lower: ScoreLimit, split: int)
    requires AboveLower(split, lower)
    ensures LowerRelaxed(Bounded(split), lower)
  {
    match lower
    case Unbounded =>
    case Bounded(bound) => assert bound <= split;
  }

  lemma SplitUpperRelaxed(split: int, upper: ScoreLimit)
    requires BelowUpper(split, upper)
    ensures UpperRelaxed(Bounded(split), upper)
  {
    match upper
    case Unbounded =>
    case Bounded(bound) => assert split <= bound;
  }

  lemma ScoreLowerRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures LowerRelaxed(Bounded(larger), Bounded(smaller))
  {
    assert smaller <= larger;
  }

  lemma ScoreUpperRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures UpperRelaxed(Bounded(smaller), Bounded(larger))
  {
    assert smaller <= larger;
  }

  ghost predicate ViewShape(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, ids, size, left, right) =>
      |ids| > 0 && ViewIdsSorted(ids) &&
      size == |ids| + ViewSize(left) + ViewSize(right) &&
      AboveLower(score, lower) && BelowUpper(score, upper) &&
      ViewShape(left, lower, Bounded(score)) &&
      ViewShape(right, Bounded(score), upper)
  }

  lemma ViewShapeChildren(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewShape(left, lower, Bounded(score)) && ViewShape(right, Bounded(score), upper)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewShape();
      assert ViewShape(left, lower, Bounded(score));
      assert ViewShape(right, Bounded(score), upper);
      ViewShapeChildren(left, lower, Bounded(score));
      ViewShapeChildren(right, Bounded(score), upper);
  }

  lemma ViewShapeNodeChildren(score: int, priority: int, ids: seq<int>, size: nat,
      left: TreeView, right: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(ViewNode(score, priority, ids, size, left, right), lower, upper)
    ensures ViewShape(left, lower, Bounded(score))
    ensures ViewShape(right, Bounded(score), upper)
  {
    reveal ViewShape();
    assert ViewShape(left, lower, Bounded(score));
    assert ViewShape(right, Bounded(score), upper);
  }

  ghost predicate ViewHeap(view: TreeView)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, left, right) =>
      (match left case EmptyView => true case ViewNode(_, childPriority, _, _, _, _) => childPriority <= priority) &&
      (match right case EmptyView => true case ViewNode(_, childPriority, _, _, _, _) => childPriority <= priority) &&
      ViewHeap(left) && ViewHeap(right)
  }

  ghost predicate ViewRootAtMost(view: TreeView, bound: int) {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, _, _) => priority <= bound
  }

  ghost predicate ViewAllPrioritiesAtMost(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, left, right) =>
      priority <= bound &&
      ViewAllPrioritiesAtMost(left, bound) && ViewAllPrioritiesAtMost(right, bound)
  }

  lemma ViewHeapImpliesPriorityBound(view: TreeView, bound: int)
    requires ViewHeap(view)
    requires ViewRootAtMost(view, bound)
    ensures ViewAllPrioritiesAtMost(view, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, priority, _, _, left, right) =>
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

  lemma ViewJoinPreservesHeap(leftView: TreeView, rightView: TreeView)
    requires ViewHeap(leftView) && ViewHeap(rightView)
    ensures ViewHeap(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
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
    case EmptyView => rightView
    case ViewNode(leftScore, leftPriority, leftIds, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView => leftView
      case ViewNode(rightScore, rightPriority, rightIds, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority then
          var joinedRight := ViewJoin(leftRight, rightView);
          ViewNode(leftScore, leftPriority, leftIds,
            |leftIds| + ViewSize(leftLeft) + ViewSize(joinedRight),
            leftLeft, joinedRight)
        else
          var joinedLeft := ViewJoin(leftView, rightLeft);
          ViewNode(rightScore, rightPriority, rightIds,
            |rightIds| + ViewSize(joinedLeft) + ViewSize(rightRight),
            joinedLeft, rightRight)
  }

  lemma ViewJoinPreservesPairs(leftView: TreeView, rightView: TreeView)
    ensures ViewPairs(ViewJoin(leftView, rightView)) == ViewPairs(leftView) + ViewPairs(rightView)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, _, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, _) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesPairs(leftRight, rightView);
        } else {
          ViewJoinPreservesPairs(leftView, rightLeft);
        }
  }

  lemma ViewJoinPreservesAllLess(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllLess(leftView, bound) && ViewAllLess(rightView, bound)
    ensures ViewAllLess(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllLess(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllLess(leftView, rightLeft, bound);
        }
  }

  lemma ViewJoinPreservesAllGreater(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllGreater(leftView, bound) && ViewAllGreater(rightView, bound)
    ensures ViewAllGreater(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllGreater(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllGreater(leftView, rightLeft, bound);
        }
  }

  lemma ViewJoinPreservesBST(leftView: TreeView, rightView: TreeView, split: int)
    requires ViewBST(leftView) && ViewBST(rightView)
    requires ViewAllLess(leftView, split) && ViewAllGreater(rightView, split)
    ensures ViewBST(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
      ViewBSTChildren(rightView);
    case ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
        ViewBSTChildren(leftView);
      case ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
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

  lemma ViewShapeRelaxLower(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires LowerRelaxed(lower, relaxed)
    ensures ViewShape(view, relaxed, upper)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert AboveLower(score, relaxed);
      ViewShapeRelaxLower(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxLower(right, Bounded(score), upper, relaxed);
  }

  lemma ViewShapeRelaxUpper(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires UpperRelaxed(upper, relaxed)
    ensures ViewShape(view, lower, relaxed)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert BelowUpper(score, relaxed);
      ViewShapeRelaxUpper(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxUpper(right, Bounded(score), upper, relaxed);
  }

  lemma ViewJoinPreservesSize(leftView: TreeView, rightView: TreeView)
    ensures ViewSize(ViewJoin(leftView, rightView)) == ViewSize(leftView) + ViewSize(rightView)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, _, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, _) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesSize(leftRight, rightView);
        } else {
          ViewJoinPreservesSize(leftView, rightLeft);
        }
  }

  lemma ViewJoinRewireLeft(score: int, priority: int, ids: seq<int>, leftView: TreeView,
      oldRightView: TreeView, rightView: TreeView)
    requires oldRightView != EmptyView
    requires rightView != EmptyView
    requires priority > (match rightView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids,
      |ids| + ViewSize(leftView) + ViewSize(ViewJoin(oldRightView, rightView)),
      leftView, ViewJoin(oldRightView, rightView)) ==
      ViewJoin(ViewNode(score, priority, ids, 0, leftView, oldRightView), rightView)
  {
    reveal ViewJoin();
  }

  lemma ViewJoinRewireLeftEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires rightView != EmptyView
    requires priority > (match rightView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) ==
      ViewJoin(ViewNode(score, priority, ids, 0, leftView, EmptyView), rightView)
  {
    reveal ViewJoin();
  }

  lemma ViewJoinRewireRight(score: int, priority: int, ids: seq<int>,
      leftView: TreeView, oldRightView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires (match leftView case EmptyView => true case ViewNode(_, p, _, _, _, _) => p <= priority)
    ensures ViewNode(score, priority, ids,
      |ids| + ViewSize(ViewJoin(leftView, oldRightView)) + ViewSize(rightView),
      ViewJoin(leftView, oldRightView), rightView) ==
      ViewJoin(leftView, ViewNode(score, priority, ids, 0, oldRightView, rightView))
  {
    reveal ViewJoin();
    match leftView
    case ViewNode(_, leftPriority, _, _, _, _) =>
      assert leftPriority <= priority;
      assert !(leftPriority > priority);
  }

  lemma ViewJoinRewireRightEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires priority >= (match leftView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) ==
      ViewJoin(leftView, ViewNode(score, priority, ids, 0, EmptyView, rightView))
  {
    reveal ViewJoin();
  }

  ghost predicate AboveLower(score: int, lower: ScoreLimit) {
    match lower
    case Unbounded => true
    case Bounded(bound) => bound < score
  }

  ghost predicate BelowUpper(score: int, upper: ScoreLimit) {
    match upper
    case Unbounded => true
    case Bounded(bound) => score < bound
  }

  lemma DisjointSetExcludes(left: set<object>, right: set<object>, item: object)
    requires left * right == {}
    requires item in left
    ensures item !in right
  {
    if item in right {
      assert item in left * right;
      assert false;
    }
  }

}
