include "QueryTreapRecursiveInsert.dfy"

module FastQueryTreapSplitMerge refines FastQueryTreapRecursiveInsert {
  class QueriesTreap ... {
    method {:isolate_assertions} SplitOwned(node: QueryNode?, key: int, ghost shape: QueryShape)
        returns (low: QueryNode?, high: QueryNode?, ghost lowShape: QueryShape,
          ghost highShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies ShapeNodes(shape)
      ensures lowShape == ShapeSplitLow(shape, key)
      ensures highShape == ShapeSplitHigh(shape, key)
      ensures ShapeRoot(lowShape) == low && ShapeRoot(highShape) == high
      ensures ShapeValid(lowShape) && ShapeValid(highShape)
      ensures ShapeOrdered(lowShape) && ShapeOrdered(highShape)
      ensures ShapeOwned(lowShape) && ShapeOwned(highShape)
      ensures ShapeBucketsValid(lowShape) && ShapeBucketsValid(highShape)
      ensures ShapeOwned(shape) && ShapeBucketsValid(shape)
      ensures ShapeArrays(shape) == old(ShapeArrays(shape))
      ensures ShapeHeapOrdered(lowShape) && ShapeHeapOrdered(highShape)
      ensures ShapeNodes(lowShape) ==
        (set n: QueryNode | n in ShapeNodes(shape) && n.key <= key)
      ensures ShapeNodes(highShape) ==
        (set n: QueryNode | n in ShapeNodes(shape) && key < n.key)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(lowShape) ==>
        ShapeAccumulatedAdd(lowShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      ensures forall n: QueryNode :: n in ShapeNodes(highShape) ==>
        ShapeAccumulatedAdd(highShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      decreases shape
    {
      ShapeSplitProperties(shape, key);
      if node == null {
        ShapeRootNullIsEmpty(shape);
        low, high := null, null;
        lowShape, highShape := QueryEmpty, QueryEmpty;
      } else {
        assert shape.QueryBranch? && shape.node == node;
        this.PushOwned(node, shape);
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
          ShapeAccumulatedAdd(shape, n.key) == old(ShapeAccumulatedAdd(shape, n.key));
        if key < node.key {
          ShapeHeapPriorityBound(shape.left, node.priority);
          label BeforeSplitLeft:
          var leftLow, leftHigh, leftLowShape, leftHighShape :=
            this.SplitOwned(node.left, key, shape.left);
          label AfterSplitLeft:
          assert ShapeOrdered(leftHighShape) && ShapeOrdered(shape.right);
          node.left := leftHigh;
          this.Pull(node);
          ShapeHeapOrderedFramed@AfterSplitLeft(leftLowShape);
          ShapeHeapOrderedFramed@AfterSplitLeft(leftHighShape);
          ShapeValidFramed@BeforeSplitLeft(shape.right);
          ShapeHeapOrderedFramed@BeforeSplitLeft(shape.right);
          assert ShapeBucketsValid(leftLowShape) && ShapeBucketsValid(leftHighShape);
          assert ShapeBucketsValid(shape.right) && node.BucketValid();
          assert leftHighShape.QueryBranch? ==> leftHighShape.node in ShapeNodes(shape.left);
          assert leftHighShape.QueryBranch? ==> leftHighShape.node.priority <= node.priority;
          low, high := leftLow, node;
          lowShape := leftLowShape;
          highShape := QueryBranch(node, leftHighShape, shape.right);
          assert ShapeOrdered(leftHighShape) && ShapeOrdered(shape.right);
          ShapeOrderedBranch(node, leftHighShape, shape.right);
          assert node.left == ShapeRoot(leftHighShape) && node.right == ShapeRoot(shape.right);
          assert node !in ShapeNodes(leftHighShape) && node !in ShapeNodes(shape.right);
          assert ShapeNodes(leftHighShape) * ShapeNodes(shape.right) == {};
          assert node.CacheValid();
          assert ShapeValid(leftHighShape) && ShapeValid(shape.right);
          ShapeValidBranch(node, leftHighShape, shape.right);
          assert ShapeHeapOrdered(highShape);
          assert ShapeBucketsValid(highShape);
          forall n: QueryNode | n in ShapeNodes(lowShape)
            ensures ShapeAccumulatedAdd(lowShape, n.key) ==
              old@BeforeSplitLeft(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeAccumulatedAddFramed@AfterSplitLeft(lowShape, n.key);
            assert n in ShapeNodes(shape.left) && n.key < node.key;
          }
          forall n: QueryNode | n in ShapeNodes(highShape)
            ensures ShapeAccumulatedAdd(highShape, n.key) ==
              old@BeforeSplitLeft(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeAccumulatedAddFramed@AfterSplitLeft(leftHighShape, n.key);
            ShapeAccumulatedAddFramed@BeforeSplitLeft(shape.right, n.key);
            if n in ShapeNodes(leftHighShape) {
              assert n in ShapeNodes(shape.left) && n.key < node.key;
            } else if n in ShapeNodes(shape.right) {
              assert node.key < n.key;
            }
          }
        } else {
          ShapeHeapPriorityBound(shape.right, node.priority);
          label BeforeSplitRight:
          var rightLow, rightHigh, rightLowShape, rightHighShape :=
            this.SplitOwned(node.right, key, shape.right);
          label AfterSplitRight:
          node.right := rightLow;
          this.Pull(node);
          ShapeHeapOrderedFramed@AfterSplitRight(rightLowShape);
          ShapeHeapOrderedFramed@AfterSplitRight(rightHighShape);
          ShapeValidFramed@BeforeSplitRight(shape.left);
          ShapeHeapOrderedFramed@BeforeSplitRight(shape.left);
          assert ShapeBucketsValid(rightLowShape) && ShapeBucketsValid(rightHighShape);
          assert ShapeBucketsValid(shape.left) && node.BucketValid();
          assert rightLowShape.QueryBranch? ==> rightLowShape.node in ShapeNodes(shape.right);
          assert rightLowShape.QueryBranch? ==> rightLowShape.node.priority <= node.priority;
          low, high := node, rightHigh;
          lowShape := QueryBranch(node, shape.left, rightLowShape);
          highShape := rightHighShape;
          assert ShapeOrdered(rightLowShape) && ShapeOrdered(shape.left);
          ShapeOrderedBranch(node, shape.left, rightLowShape);
          assert node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(rightLowShape);
          assert node !in ShapeNodes(shape.left) && node !in ShapeNodes(rightLowShape);
          assert ShapeNodes(shape.left) * ShapeNodes(rightLowShape) == {};
          assert node.CacheValid();
          assert ShapeValid(shape.left) && ShapeValid(rightLowShape);
          ShapeValidBranch(node, shape.left, rightLowShape);
          assert ShapeHeapOrdered(lowShape);
          assert ShapeBucketsValid(lowShape);
          forall n: QueryNode | n in ShapeNodes(highShape)
            ensures ShapeAccumulatedAdd(highShape, n.key) ==
              old@BeforeSplitRight(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeAccumulatedAddFramed@AfterSplitRight(highShape, n.key);
            assert n in ShapeNodes(shape.right) && node.key < n.key;
          }
          forall n: QueryNode | n in ShapeNodes(lowShape)
            ensures ShapeAccumulatedAdd(lowShape, n.key) ==
              old@BeforeSplitRight(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeAccumulatedAddFramed@AfterSplitRight(rightLowShape, n.key);
            ShapeAccumulatedAddFramed@BeforeSplitRight(shape.left, n.key);
            if n in ShapeNodes(rightLowShape) {
              assert n in ShapeNodes(shape.right) && node.key < n.key;
            } else if n in ShapeNodes(shape.left) {
              assert n.key < node.key;
            }
          }
        }
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items);
        ShapeArraysFramed(shape);
      }
    }

    method Split(node: QueryNode?, key: int, ghost shape: QueryShape := QueryEmpty)
        returns (low: QueryNode?, high: QueryNode?)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies ShapeNodes(shape)
      ensures ShapeRoot(ShapeSplitLow(shape, key)) == low
      ensures ShapeRoot(ShapeSplitHigh(shape, key)) == high
      ensures ShapeValid(ShapeSplitLow(shape, key)) && ShapeValid(ShapeSplitHigh(shape, key))
      ensures ShapeOrdered(ShapeSplitLow(shape, key)) && ShapeOrdered(ShapeSplitHigh(shape, key))
      ensures ShapeOwned(ShapeSplitLow(shape, key)) && ShapeOwned(ShapeSplitHigh(shape, key))
      ensures ShapeBucketsValid(ShapeSplitLow(shape, key)) &&
        ShapeBucketsValid(ShapeSplitHigh(shape, key))
      ensures ShapeOwned(shape) && ShapeBucketsValid(shape)
      ensures ShapeArrays(shape) == old(ShapeArrays(shape))
      ensures ShapeHeapOrdered(ShapeSplitLow(shape, key)) &&
        ShapeHeapOrdered(ShapeSplitHigh(shape, key))
      ensures ShapeNodes(ShapeSplitLow(shape, key)) ==
        (set n: QueryNode | n in ShapeNodes(shape) && n.key <= key)
      ensures ShapeNodes(ShapeSplitHigh(shape, key)) ==
        (set n: QueryNode | n in ShapeNodes(shape) && key < n.key)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(ShapeSplitLow(shape, key)) ==>
        ShapeAccumulatedAdd(ShapeSplitLow(shape, key), n.key) ==
          old(ShapeAccumulatedAdd(shape, n.key))
      ensures forall n: QueryNode :: n in ShapeNodes(ShapeSplitHigh(shape, key)) ==>
        ShapeAccumulatedAdd(ShapeSplitHigh(shape, key), n.key) ==
          old(ShapeAccumulatedAdd(shape, n.key))
    {
      var lowRoot, highRoot, lowShape, highShape := this.SplitOwned(node, key, shape);
      low, high := lowRoot, highRoot;
    }

    method {:isolate_assertions} PushMergeRootsOwned(left: QueryNode, right: QueryNode,
        ghost leftShape: QueryShape, ghost rightShape: QueryShape)
      requires ShapeRoot(leftShape) == left && ShapeRoot(rightShape) == right
      requires ShapeValid(leftShape) && ShapeValid(rightShape)
      requires ShapeOrdered(leftShape) && ShapeOrdered(rightShape)
      requires ShapeOwned(leftShape) && ShapeOwned(rightShape)
      requires ShapeBucketsValid(leftShape) && ShapeBucketsValid(rightShape)
      requires ShapeHeapOrdered(leftShape) && ShapeHeapOrdered(rightShape)
      requires ShapeNodes(leftShape) * ShapeNodes(rightShape) == {}
      requires forall n: QueryNode :: n in ShapeNodes(leftShape) ==> allocated(n)
      requires forall n: QueryNode :: n in ShapeNodes(rightShape) ==> allocated(n)
      modifies ShapeNodes(leftShape), ShapeNodes(rightShape)
      ensures ShapeValid(leftShape) && ShapeValid(rightShape)
      ensures ShapeOrdered(leftShape) && ShapeOrdered(rightShape)
      ensures ShapeOwned(leftShape) && ShapeOwned(rightShape)
      ensures ShapeBucketsValid(leftShape) && ShapeBucketsValid(rightShape)
      ensures ShapeHeapOrdered(leftShape) && ShapeHeapOrdered(rightShape)
      ensures left.add == 0 && right.add == 0
      ensures left.left == old(left.left) && left.right == old(left.right)
      ensures right.left == old(right.left) && right.right == old(right.right)
      ensures ShapeArrays(leftShape) == old(ShapeArrays(leftShape))
      ensures ShapeArrays(rightShape) == old(ShapeArrays(rightShape))
      ensures forall n: QueryNode :: n in ShapeNodes(leftShape) + ShapeNodes(rightShape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(leftShape) ==>
        ShapeAccumulatedAdd(leftShape, n.key) == old(ShapeAccumulatedAdd(leftShape, n.key))
      ensures forall n: QueryNode :: n in ShapeNodes(rightShape) ==>
        ShapeAccumulatedAdd(rightShape, n.key) == old(ShapeAccumulatedAdd(rightShape, n.key))
    {
      label BeforePushLeft:
      this.PushOwned(left, leftShape);
      assert unchanged(ShapeNodes(rightShape));
      assert ShapeValid(rightShape) && ShapeOrdered(rightShape) && ShapeOwned(rightShape);
      assert ShapeBucketsValid(rightShape);
      ShapeHeapOrderedFramed@BeforePushLeft(rightShape);
      forall n: QueryNode | n in ShapeNodes(rightShape)
        ensures ShapeAccumulatedAdd(rightShape, n.key) ==
          old(ShapeAccumulatedAdd(rightShape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforePushLeft(rightShape, n.key);
      }
      label BeforePushRight:
      this.PushOwned(right, rightShape);
      assert unchanged@BeforePushRight(ShapeNodes(leftShape));
      ShapeHeapOrderedFramed@BeforePushRight(leftShape);
      assert ShapeValid(leftShape) && ShapeOrdered(leftShape) && ShapeOwned(leftShape);
      assert ShapeBucketsValid(leftShape);
      forall n: QueryNode | n in ShapeNodes(leftShape)
        ensures ShapeAccumulatedAdd(leftShape, n.key) ==
          old(ShapeAccumulatedAdd(leftShape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforePushRight(leftShape, n.key);
      }
    }

    method {:isolate_assertions} LinkMergeChildOwned(node: QueryNode, isLeft: bool,
        child: QueryNode?, ghost joined: QueryShape)
      requires joined.QueryBranch? && joined.node == node
      requires ShapeRoot(if isLeft then joined.left else joined.right) == child
      requires ShapeValid(joined.left) && ShapeValid(joined.right)
      requires ShapeOrdered(joined) && ShapeOwned(joined) && ShapeBucketsValid(joined)
      requires ShapeHeapOrdered(joined)
      requires node !in ShapeNodes(joined.left) && node !in ShapeNodes(joined.right)
      requires ShapeNodes(joined.left) * ShapeNodes(joined.right) == {}
      requires forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n)
      requires isLeft ==> node.right == ShapeRoot(joined.right)
      requires !isLeft ==> node.left == ShapeRoot(joined.left)
      modifies node
      ensures ShapeValid(joined) && ShapeOrdered(joined)
      ensures ShapeOwned(joined) && ShapeBucketsValid(joined) && ShapeHeapOrdered(joined)
      ensures forall n: QueryNode :: n in ShapeNodes(joined) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall k: int :: ShapeAccumulatedAdd(joined, k) == old(ShapeAccumulatedAdd(joined, k))
    {
      label Entry:
      if isLeft {
        node.left := child;
      } else {
        node.right := child;
      }
      assert node.left != node && node.right != node;
      this.Pull(node);
      assert ShapeNodes(joined.left) <= ShapeNodes(joined);
      assert ShapeNodes(joined.right) <= ShapeNodes(joined);
      assert unchanged@Entry(ShapeNodes(joined.left));
      assert unchanged@Entry(ShapeNodes(joined.right));
      assert ShapeValid(joined.left) && ShapeValid(joined.right);
      assert ShapeOrdered(joined.left) && ShapeOrdered(joined.right);
      assert ShapeValid(joined) && ShapeOrdered(joined);
      assert ShapeOwned(joined) && ShapeBucketsValid(joined);
      ShapeHeapOrderedFramed@Entry(joined);
      forall k: int
        ensures ShapeAccumulatedAdd(joined, k) == old(ShapeAccumulatedAdd(joined, k))
      {
        ShapeAccumulatedAddFramed@Entry(joined, k);
      }
    }

    method {:isolate_assertions} MergeOwned(left: QueryNode?, right: QueryNode?,
        ghost ls: QueryShape, ghost rs: QueryShape)
        returns (root: QueryNode?, ghost joined: QueryShape)
      requires ShapeRoot(ls) == left && ShapeRoot(rs) == right
      requires ShapeValid(ls) && ShapeValid(rs)
      requires ShapeOrdered(ls) && ShapeOrdered(rs)
      requires ShapeOwned(ls) && ShapeOwned(rs)
      requires ShapeBucketsValid(ls) && ShapeBucketsValid(rs)
      requires ShapeHeapOrdered(ls) && ShapeHeapOrdered(rs)
      requires ShapeNodes(ls) * ShapeNodes(rs) == {}
      requires ShapeArrays(ls) * ShapeArrays(rs) == {}
      requires forall a: QueryNode, b: QueryNode ::
        (a in ShapeNodes(ls) && b in ShapeNodes(rs)) ==> a.key < b.key
      requires forall n: QueryNode :: n in ShapeNodes(ls) ==> allocated(n)
      requires forall n: QueryNode :: n in ShapeNodes(rs) ==> allocated(n)
      modifies ShapeNodes(ls), ShapeNodes(rs)
      decreases ls, rs
      ensures ShapeRoot(joined) == root
      ensures ShapeValid(joined) && ShapeOrdered(joined) && ShapeOwned(joined)
      ensures ShapeBucketsValid(joined) && ShapeHeapOrdered(joined)
      ensures ShapeNodes(joined) == ShapeNodes(ls) + ShapeNodes(rs)
      ensures joined.QueryBranch? ==>
        (ls.QueryBranch? && joined.node == ls.node) ||
        (rs.QueryBranch? && joined.node == rs.node)
      ensures forall n: QueryNode :: n in ShapeNodes(ls) + ShapeNodes(rs) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(ls) ==>
        ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(ls, n.key))
      ensures forall n: QueryNode :: n in ShapeNodes(rs) ==>
        ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(rs, n.key))
    {
      if left == null {
        assert ls.QueryEmpty?;
        root, joined := right, rs;
        return;
      }
      if right == null {
        assert rs.QueryEmpty?;
        root, joined := left, ls;
        return;
      }
      assert ls.QueryBranch? && rs.QueryBranch?;
      assert ls.node == left && rs.node == right;
      this.PushMergeRootsOwned(left, right, ls, rs);
      label AfterPush:
      assert ShapeNodes(ls.left) <= ShapeNodes(ls) && ShapeNodes(ls.right) <= ShapeNodes(ls);
      assert ShapeNodes(rs.left) <= ShapeNodes(rs) && ShapeNodes(rs.right) <= ShapeNodes(rs);
      assert left.add == 0 && right.add == 0;
      assert forall n: QueryNode :: n in ShapeNodes(ls) ==>
        ShapeAccumulatedAdd(ls, n.key) == old(ShapeAccumulatedAdd(ls, n.key));
      assert forall n: QueryNode :: n in ShapeNodes(rs) ==>
        ShapeAccumulatedAdd(rs, n.key) == old(ShapeAccumulatedAdd(rs, n.key));
      assert forall n: QueryNode :: n in ShapeNodes(ls.left) ==>
        n.key < left.key && old(ShapeAccumulatedAdd(ls, n.key)) ==
          ShapeAccumulatedAdd(ls.left, n.key);
      assert forall n: QueryNode :: n in ShapeNodes(ls.right) ==>
        left.key < n.key && old(ShapeAccumulatedAdd(ls, n.key)) ==
          ShapeAccumulatedAdd(ls.right, n.key);
      assert old(ShapeAccumulatedAdd(ls, left.key)) == left.localAdd;
      assert forall n: QueryNode :: n in ShapeNodes(rs.left) ==>
        n.key < right.key && old(ShapeAccumulatedAdd(rs, n.key)) ==
          ShapeAccumulatedAdd(rs.left, n.key);
      assert forall n: QueryNode :: n in ShapeNodes(rs.right) ==>
        right.key < n.key && old(ShapeAccumulatedAdd(rs, n.key)) ==
          ShapeAccumulatedAdd(rs.right, n.key);
      assert old(ShapeAccumulatedAdd(rs, right.key)) == right.localAdd;
      if left.priority > right.priority {
        var child, childShape := this.MergeOwned(left.right, right, ls.right, rs);
        assert ShapeNodes(childShape) == ShapeNodes(ls.right) + ShapeNodes(rs);
        assert left !in ShapeNodes(ls.right) + ShapeNodes(rs);
        assert unchanged@AfterPush(ShapeNodes(ls.left) + {left});
        ShapeHeapOrderedFramed@AfterPush(ls.left);
        assert ShapeValid(ls.left) && ShapeOrdered(ls.left) && ShapeBucketsValid(ls.left);
        assert left.BucketValid();
        joined := QueryBranch(left, ls.left, childShape);
        ShapeDisjointArraysOwnedTogether(ls, rs);
        forall n: QueryNode | n in ShapeNodes(ls)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(ls, n.key))
        {
          if n in ShapeNodes(ls.left) {
            ShapeAccumulatedAddFramed@AfterPush(ls.left, n.key);
            assert n.key < left.key;
            assert ShapeAccumulatedAdd(joined, n.key) == left.add + ShapeAccumulatedAdd(ls.left, n.key);
          } else if n == left {
            assert left.add == 0 && left.localAdd == old@AfterPush(left.localAdd);
            assert ShapeAccumulatedAdd(joined, n.key) == left.add + left.localAdd;
          } else {
            assert n in ShapeNodes(ls.right) && left.key < n.key;
            assert ShapeAccumulatedAdd(joined, n.key) == left.add + ShapeAccumulatedAdd(childShape, n.key);
            assert ShapeAccumulatedAdd(childShape, n.key) == old(ShapeAccumulatedAdd(ls, n.key));
          }
        }
        forall n: QueryNode | n in ShapeNodes(rs)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(rs, n.key))
        {
          assert left.key < n.key;
          assert ShapeAccumulatedAdd(joined, n.key) == left.add + ShapeAccumulatedAdd(childShape, n.key);
          assert ShapeAccumulatedAdd(childShape, n.key) == old(ShapeAccumulatedAdd(rs, n.key));
        }
        this.LinkMergeChildOwned(left, false, child, joined);
        root := left;
      } else {
        var child, childShape := this.MergeOwned(left, right.left, ls, rs.left);
        assert ShapeNodes(childShape) == ShapeNodes(ls) + ShapeNodes(rs.left);
        assert right !in ShapeNodes(ls) + ShapeNodes(rs.left);
        assert unchanged@AfterPush(ShapeNodes(rs.right) + {right});
        ShapeHeapOrderedFramed@AfterPush(rs.right);
        assert ShapeValid(rs.right) && ShapeOrdered(rs.right) && ShapeBucketsValid(rs.right);
        assert right.BucketValid();
        joined := QueryBranch(right, childShape, rs.right);
        ShapeDisjointArraysOwnedTogether(ls, rs);
        forall n: QueryNode | n in ShapeNodes(rs)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(rs, n.key))
        {
          if n in ShapeNodes(rs.right) {
            ShapeAccumulatedAddFramed@AfterPush(rs.right, n.key);
            assert right.key < n.key;
            assert ShapeAccumulatedAdd(joined, n.key) == right.add + ShapeAccumulatedAdd(rs.right, n.key);
          } else if n == right {
            assert right.add == 0 && right.localAdd == old@AfterPush(right.localAdd);
            assert ShapeAccumulatedAdd(joined, n.key) == right.add + right.localAdd;
          } else {
            assert n in ShapeNodes(rs.left) && n.key < right.key;
            assert ShapeAccumulatedAdd(joined, n.key) == right.add + ShapeAccumulatedAdd(childShape, n.key);
            assert ShapeAccumulatedAdd(childShape, n.key) == old(ShapeAccumulatedAdd(rs, n.key));
          }
        }
        forall n: QueryNode | n in ShapeNodes(ls)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(ls, n.key))
        {
          assert n.key < right.key;
          assert ShapeAccumulatedAdd(joined, n.key) == right.add + ShapeAccumulatedAdd(childShape, n.key);
          assert ShapeAccumulatedAdd(childShape, n.key) == old(ShapeAccumulatedAdd(ls, n.key));
        }
        this.LinkMergeChildOwned(right, true, child, joined);
        root := right;
      }
    }

  }
}
