include "DocsTreapInsert.dfy"

module FastDocsTreapRemove refines FastDocsTreapInsert {
  class DocsTreap ... {
    method {:isolate_assertions} Merge(left: DocNode?, right: DocNode?, ghost split: int) returns (result: DocNode?)
      requires GlobalInvariant(left) && GlobalInvariant(right)
      requires ViewAllLess(ViewOf(left), split) && ViewAllGreater(ViewOf(right), split)
      requires GlobalFootprint(left) * GlobalFootprint(right) == {}
      modifies GlobalFootprint(left) + GlobalFootprint(right)
      decreases Size(left) + Size(right)
      ensures left != null || right != null ==> result != null
      ensures ViewOf(result) == ViewJoin(old(ViewOf(left)), old(ViewOf(right)))
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(left))) + old(ViewPairs(ViewOf(right)))
      ensures result == null || result.size == ViewSize(result.view)
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures GlobalInvariant(result)
      ensures GlobalFootprint(result) == old(GlobalFootprint(left) + GlobalFootprint(right))
      ensures old(GlobalSorted(left) && GlobalSorted(right)) ==> GlobalSorted(result)
      ensures forall bound: int ::
        old(ViewAllLess(ViewOf(left), bound) && ViewAllLess(ViewOf(right), bound)) ==>
        ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int ::
        old(ViewAllGreater(ViewOf(left), bound) && ViewAllGreater(ViewOf(right), bound)) ==>
        ViewAllGreater(ViewOf(result), bound)
    {
      ghost var oldLeftView := ViewOf(left);
      ghost var oldRightView := ViewOf(right);
      ViewJoinPreservesPairs(oldLeftView, oldRightView);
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

      }
      else if right == null {
        result := left;
        reveal ViewJoin();
        assert result == null || result.view == ViewJoin(oldLeftView, oldRightView);
        GlobalSizeView(result);
         assert result == null || result.size == ViewSize(result.view);

      }
      else if left.priority > right.priority {
        GlobalChildren(left);
        GlobalChildrenDisjoint(left);
        if inputsSorted { GlobalSortedChildren(left); }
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
        ghost var oldFarFootprint := GlobalFootprint(oldFarChild);
        assert GlobalFootprint(left.left) * (GlobalFootprint(left.right) + GlobalFootprint(right)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild.ids);
        }
        GlobalSizeView(left.left);
        label BeforeLeftMerge:
        left.right := this.Merge(left.right, right, split);
        assert unchanged@BeforeLeftMerge(oldFarFootprint);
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
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert parentRight == oldMiddleView;
            reveal ViewOf();
            assert oldMiddleView != EmptyView;
            match oldRightView
            case ViewNode(_, rightPriority, _, _, _, _) => assert parentPriority > rightPriority;
            ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);


        } else {
          assert oldRightView != EmptyView;
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldRightView
            case ViewNode(_, rightPriority, _, _, _, _) => assert parentPriority > rightPriority;
            ViewJoinRewireLeftEmpty(parentScore, parentPriority, parentIds, parentLeft, oldRightView);


        }



        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);
        } else {
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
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
        if inputsSorted { GlobalSortedChildren(right); }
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
        ghost var oldFarFootprint := GlobalFootprint(oldFarChild);
        assert GlobalFootprint(right.right) * (GlobalFootprint(left) + GlobalFootprint(right.left)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild.ids);
        }

        GlobalSizeView(right.right);
        label BeforeRightMerge:
        right.left := this.Merge(left, right.left, split);
        assert unchanged@BeforeRightMerge(oldFarFootprint);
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
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            reveal ViewOf();
            assert parentLeft == oldMiddleView;

            assert oldMiddleView != EmptyView;
            match oldLeftView
            case ViewNode(_, leftPriority, _, _, _, _) => assert leftPriority <= parentPriority;

        } else {
          assert oldLeftView != EmptyView;
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldLeftView
            case ViewNode(_, leftPriority, _, _, _, _) => assert leftPriority <= parentPriority;

        }



        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireRight(parentScore, parentPriority, parentIds, oldLeftView, oldMiddleView, parentRight);
        } else {
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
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

    method {:isolate_assertions} RemoveAt(node: DocNode?, score: int, id: int) returns (result: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      modifies GlobalFootprint(node)
      decreases Size(node)
      ensures GlobalInvariant(result) && GlobalSorted(result)
      ensures GlobalFootprint(result) <= old(GlobalFootprint(node))
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures result == null || result.size == ViewSize(result.view)
      ensures node != null ==> ViewRootAtMost(ViewOf(result), old(node.priority))
      ensures forall bound: int :: old(ViewAllLess(ViewOf(node), bound)) ==> ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int :: old(ViewAllGreater(ViewOf(node), bound)) ==> ViewAllGreater(ViewOf(result), bound)
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) - {(score, id)}
    {
      if node == null { result := null; return; }
      ghost var initialView := ViewOf(node);
      ghost var initialFootprint := GlobalFootprint(node);
      ghost var initialLocalOwned := node.localOwned;
      ghost var initialLeftOwned := Owned(node.left);
      ghost var initialRightOwned := Owned(node.right);
      GlobalChildren(node);
      GlobalSortedChildren(node);
      GlobalChildrenDisjoint(node);
      ViewBSTNodeChildren(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
      ghost var originalLeft := ViewOf(node.left);
      ghost var originalRight := ViewOf(node.right);
      ghost var originalIds := node.ids[..node.count];
      if score <= node.score { ViewGreaterExcludes(originalRight, node.score, score, id); }
      if score >= node.score { ViewLessExcludes(originalLeft, node.score, score, id); }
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
        label BeforeLeftRemoval:
        node.left := this.RemoveAt(node.left, score, id);
        assert unchanged@BeforeLeftRemoval(farFootprint);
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
        label BeforeRightRemoval:
        node.right := this.RemoveAt(node.right, score, id);
        assert unchanged@BeforeRightRemoval(farFootprint);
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

    method {:isolate_assertions} Remove(score: int, id: int)
      requires this.Valid()
      modifies this, this.Footprint()
      ensures this.Valid()
      ensures ViewPairs(ViewOf(this.root)) == old(ViewPairs(ViewOf(this.root))) - {(score, id)}
      ensures this.Footprint() <= old(this.Footprint())
    {
      this.root := this.RemoveAt(this.root, score, id);
    }

  }
}
