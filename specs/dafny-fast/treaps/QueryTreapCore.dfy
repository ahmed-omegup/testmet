include "QueryShapes.dfy"

module FastQueryTreapCore {
  import opened FastQueryNodes
  import opened FastQueryShapes

  class QueriesTreap {
    var root: QueryNode?
    var scratch: array<int>
    var used: nat

    constructor(capacity: nat)
      ensures this.root == null && this.used == 0 && fresh(this.scratch)
    {
      this.root := null;
      this.scratch := new int[if capacity < 8 then capacity else 8];
      this.used := 0;
    }

    method {:isolate_assertions} ApplySubtreeAddOwned(node: QueryNode, delta: int,
        ghost shape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies node
      ensures ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      ensures ShapeBucketsValid(shape)
      ensures old(ShapeHeapOrdered(shape)) ==> ShapeHeapOrdered(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) &&
        n.priority == old(n.priority) &&
        n.left == old(n.left) && n.right == old(n.right)
      ensures forall key: int ::
        ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key)) + delta
    {
      assert shape.QueryBranch? && shape.node == node;
      assert node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right);
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      node.add := node.add + delta;
      node.subtreeMax := node.subtreeMax + delta;
      assert unchanged(ShapeNodes(shape.left));
      assert unchanged(ShapeNodes(shape.right));
      assert ShapeValid(shape.left) && ShapeValid(shape.right);
      assert ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape);
      assert ShapeBucketsValid(shape);
      if old(ShapeHeapOrdered(shape)) {
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority);
        ShapeHeapOrderedFramed(shape);
      }
      forall key: int
        ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key)) + delta
      {
        ShapeRootAddShift(shape, key, delta);
      }
    }

    method Pull(node: QueryNode)
      requires node.left != node && node.right != node
      modifies node
      ensures node.CacheValid()
      ensures node.subtreeMax == old(node.ExpectedMax())
      ensures node.subtreeCap == old(node.ExpectedCap())
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.add == old(node.add) && node.localAdd == old(node.localAdd)
      ensures node.localMax == old(node.localMax) && node.localCap == old(node.localCap)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.priority == old(node.priority)
      ensures old(node.BucketValid()) ==> node.BucketValid()
    {
      var max := node.localMax + node.localAdd;
      var cap := node.localCap;
      if node.left != null {
        if node.left.subtreeMax > max { max := node.left.subtreeMax; }
        if node.left.subtreeCap > cap { cap := node.left.subtreeCap; }
      }
      if node.right != null {
        if node.right.subtreeMax > max { max := node.right.subtreeMax; }
        if node.right.subtreeCap > cap { cap := node.right.subtreeCap; }
      }
      node.subtreeMax, node.subtreeCap := max + node.add, cap;
    }

    method InsertAtExistingKey(node: QueryNode, id: int, effective: int,
        maxCap: int, accumulated: int)
      requires node.BucketValid() && node.count > 0
      requires node.CacheValid()
      requires node.left != node && node.right != node
      modifies node, node.items
      ensures node.BucketValid() && node.CacheValid()
      ensures node.count == old(node.count) + 1
      ensures node.items[..old(node.count)] == old(node.items[..node.count])
      ensures node.items == old(node.items) || fresh(node.items)
      ensures old(node.count) == old(node.items.Length) ==> fresh(node.items)
      ensures old(node.count) < old(node.items.Length) ==> node.items == old(node.items)
      ensures node.items[old(node.count)] != null
      ensures fresh(node.items[old(node.count)])
      ensures node.items[old(node.count)].id == id
      ensures node.items[old(node.count)].baseScore +
        node.localAdd + node.add + accumulated == effective
      ensures node.items[old(node.count)].maxCap == maxCap
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.priority == old(node.priority)
      ensures node.add == old(node.add) && node.localAdd == old(node.localAdd)
      ensures node.subtreeMax == node.ExpectedMax() &&
        node.subtreeCap == node.ExpectedCap()
    {
      node.Insert(id, effective - accumulated - node.add - node.localAdd, maxCap);
      this.Pull(node);
    }

    method InsertNewLeftWithoutRotation(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int)
        returns (inserted: QueryNode)
      requires node.BucketValid() && node.CacheValid()
      requires node.left == null && node.right != node
      requires key < node.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies node
      ensures fresh(inserted)
      ensures inserted.key == key && inserted.priority <= node.priority
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.add == 0 && inserted.localAdd == 0
      ensures inserted.left == null && inserted.right == null
      ensures inserted.BucketValid() && inserted.CacheValid()
      ensures inserted.count == 1 && inserted.items[0].id == id
      ensures inserted.items[0].baseScore + accumulated == effective
      ensures inserted.items[0].maxCap == maxCap
      ensures inserted.subtreeMax == effective - accumulated &&
        inserted.subtreeCap == maxCap
      ensures node.left == inserted && node.right == old(node.right)
      ensures node.priority == old(node.priority)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.localMax == old(node.localMax) && node.localCap == old(node.localCap)
      ensures node.localAdd == old(node.localAdd) && node.add == old(node.add)
      ensures node.BucketValid() && node.CacheValid()
      ensures node.subtreeMax == node.ExpectedMax() &&
        node.subtreeCap == node.ExpectedCap()
    {
      inserted := new QueryNode(key, id, effective - accumulated, maxCap);
      node.left := inserted;
      this.Pull(node);
    }

    method InsertNewRightWithoutRotation(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int)
        returns (inserted: QueryNode)
      requires node.BucketValid() && node.CacheValid()
      requires node.right == null && node.left != node
      requires key > node.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies node
      ensures fresh(inserted)
      ensures inserted.key == key && inserted.priority <= node.priority
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.add == 0 && inserted.localAdd == 0
      ensures inserted.left == null && inserted.right == null
      ensures inserted.BucketValid() && inserted.CacheValid()
      ensures inserted.count == 1 && inserted.items[0].id == id
      ensures inserted.items[0].baseScore + accumulated == effective
      ensures inserted.items[0].maxCap == maxCap
      ensures inserted.subtreeMax == effective - accumulated &&
        inserted.subtreeCap == maxCap
      ensures node.right == inserted && node.left == old(node.left)
      ensures node.priority == old(node.priority)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.localMax == old(node.localMax) && node.localCap == old(node.localCap)
      ensures node.localAdd == old(node.localAdd) && node.add == old(node.add)
      ensures node.BucketValid() && node.CacheValid()
      ensures node.subtreeMax == node.ExpectedMax() &&
        node.subtreeCap == node.ExpectedCap()
    {
      inserted := new QueryNode(key, id, effective - accumulated, maxCap);
      node.right := inserted;
      this.Pull(node);
    }

    method Push(node: QueryNode)
      requires node.left != node && node.right != node
      requires node.left == null || node.right == null || node.left != node.right
      requires node.left == null ||
        ((node.left.left == null || node.left.left !in {node, node.left, node.right}) &&
         (node.left.right == null || node.left.right !in {node, node.left, node.right}))
      requires node.right == null ||
        ((node.right.left == null || node.right.left !in {node, node.left, node.right}) &&
         (node.right.right == null || node.right.right !in {node, node.left, node.right}))
      modifies node, node.left, node.right
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.left != null ==>
        node.left.key == old(node.left.key) &&
        node.left.priority == old(node.left.priority)
      ensures node.right != null ==>
        node.right.key == old(node.right.key) &&
        node.right.priority == old(node.right.priority)
      ensures node.add == 0 && node.localAdd == old(node.localAdd + node.add)
      ensures node.subtreeMax == old(node.subtreeMax) && node.subtreeCap == old(node.subtreeCap)
      ensures node.localMax == old(node.localMax) && node.localCap == old(node.localCap)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.priority == old(node.priority)
      ensures old(node.BucketValid()) ==> node.BucketValid()
      ensures forall i: nat :: i < node.count && i < node.items.Length && node.items[i] != null ==>
        node.items[i].baseScore + node.localAdd + node.add ==
          old(node.items[i].baseScore + node.localAdd + node.add)
      ensures node.left != null && old(node.left.BucketValid()) ==> node.left.BucketValid()
      ensures node.right != null && old(node.right.BucketValid()) ==> node.right.BucketValid()
      ensures node.left != null ==> (node.left.add == old(node.left.add + node.add) &&
        node.left.subtreeMax == old(node.left.subtreeMax + node.add) &&
        node.left.subtreeCap == old(node.left.subtreeCap) &&
        node.left.items == old(node.left.items) && node.left.count == old(node.left.count) &&
        node.left.left == old(node.left.left) && node.left.right == old(node.left.right) &&
        node.left.localAdd == old(node.left.localAdd) &&
        node.left.localMax == old(node.left.localMax) && node.left.localCap == old(node.left.localCap))
      ensures node.right != null ==> (node.right.add == old(node.right.add + node.add) &&
        node.right.subtreeMax == old(node.right.subtreeMax + node.add) &&
        node.right.subtreeCap == old(node.right.subtreeCap) &&
        node.right.items == old(node.right.items) && node.right.count == old(node.right.count) &&
        node.right.left == old(node.right.left) && node.right.right == old(node.right.right) &&
        node.right.localAdd == old(node.right.localAdd) &&
        node.right.localMax == old(node.right.localMax) && node.right.localCap == old(node.right.localCap))
      ensures old(node.CacheValid()) ==> node.CacheValid()
      ensures node.left != null && old(node.left.CacheValid()) ==> node.left.CacheValid()
      ensures node.right != null && old(node.right.CacheValid()) ==> node.right.CacheValid()
      ensures node.left != null ==> forall i: nat ::
        i < node.left.count && i < node.left.items.Length && node.left.items[i] != null ==>
        node.left.items[i].baseScore + node.left.localAdd + node.left.add + node.add ==
          old(node.left.items[i].baseScore + node.left.localAdd + node.left.add + node.add)
      ensures node.right != null ==> forall i: nat ::
        i < node.right.count && i < node.right.items.Length && node.right.items[i] != null ==>
        node.right.items[i].baseScore + node.right.localAdd + node.right.add + node.add ==
          old(node.right.items[i].baseScore + node.right.localAdd + node.right.add + node.add)
    {
      if node.add != 0 {
        if node.left != null {
          node.left.add := node.left.add + node.add;
          node.left.subtreeMax := node.left.subtreeMax + node.add;
        }
        if node.right != null {
          node.right.add := node.right.add + node.add;
          node.right.subtreeMax := node.right.subtreeMax + node.add;
        }
        node.localAdd := node.localAdd + node.add;
        node.add := 0;
      }
    }

    method {:isolate_assertions} PushOwned(node: QueryNode, ghost shape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies node, node.left, node.right
      ensures ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      ensures ShapeBucketsValid(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures old(ShapeHeapOrdered(shape)) ==> ShapeHeapOrdered(shape)
      ensures node.add == 0 && node.localAdd == old(node.localAdd + node.add)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.priority == old(node.priority) && node.items == old(node.items)
      ensures node.left != null ==>
        node.left.add == old(node.left.add + node.add) &&
        node.left.priority == old(node.left.priority) &&
        node.left.localAdd == old(node.left.localAdd) &&
        node.left.items == old(node.left.items)
      ensures node.right != null ==>
        node.right.add == old(node.right.add + node.add) &&
        node.right.priority == old(node.right.priority) &&
        node.right.localAdd == old(node.right.localAdd) &&
        node.right.items == old(node.right.items)
      ensures forall key: int ::
        (key == node.key ||
          (key < node.key && shape.left.QueryBranch?) ||
          (key > node.key && shape.right.QueryBranch?)) ==>
        ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key))
    {
      ShapePushPreconditions(shape);
      assert shape.QueryBranch? && shape.node == node;
      ghost var left := shape.left;
      ghost var right := shape.right;
      if left.QueryBranch? {
        assert ShapeValid(left) && ShapeOrdered(left);
        assert ShapeValid(left.left) && ShapeValid(left.right);
        assert ShapeOrdered(left.left) && ShapeOrdered(left.right);
        assert ShapeNodes(left.left) <= ShapeNodes(shape);
        assert ShapeNodes(left.right) <= ShapeNodes(shape);
        assert forall n: QueryNode :: n in ShapeNodes(left.left) + ShapeNodes(left.right) ==> allocated(n);
        assert ShapeNodes(left.left) * {node, left.node, node.right} == {};
        assert ShapeNodes(left.right) * {node, left.node, node.right} == {};
      }
      if right.QueryBranch? {
        assert ShapeValid(right) && ShapeOrdered(right);
        assert ShapeValid(right.left) && ShapeValid(right.right);
        assert ShapeOrdered(right.left) && ShapeOrdered(right.right);
        assert ShapeNodes(right.left) <= ShapeNodes(shape);
        assert ShapeNodes(right.right) <= ShapeNodes(shape);
        assert forall n: QueryNode :: n in ShapeNodes(right.left) + ShapeNodes(right.right) ==> allocated(n);
        assert ShapeNodes(right.left) * {node, node.left, right.node} == {};
        assert ShapeNodes(right.right) * {node, node.left, right.node} == {};
      }
      this.Push(node);
      if left.QueryBranch? {
        assert unchanged(ShapeNodes(left.left));
        assert unchanged(ShapeNodes(left.right));
        assert ShapeValid(left.left) && ShapeValid(left.right);
        assert ShapeOrdered(left.left) && ShapeOrdered(left.right);
        assert ShapeValid(left) && ShapeOrdered(left);
      }
      if right.QueryBranch? {
        assert unchanged(ShapeNodes(right.left));
        assert unchanged(ShapeNodes(right.right));
        assert ShapeValid(right.left) && ShapeValid(right.right);
        assert ShapeOrdered(right.left) && ShapeOrdered(right.right);
        assert ShapeValid(right) && ShapeOrdered(right);
      }
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items);
      assert ShapeOwned(shape);
      assert ShapeBucketsValid(shape);
      if old(ShapeHeapOrdered(shape)) {
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority);
        ShapeHeapOrderedFramed(shape);
      }
      forall key: int |
          key == node.key ||
          (key < node.key && shape.left.QueryBranch?) ||
          (key > node.key && shape.right.QueryBranch?)
        ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key))
      {
        ShapePushPreservesAccumulatedAdd(shape, key);
      }
    }

    method RotateRight(node: QueryNode) returns (root: QueryNode)
      requires node.BucketValid()
      requires node.left != null
      requires node.left != node && node.right != node
      requires node.left.priority > node.priority
      requires node.add == 0
      requires node.left.add == 0
      requires node.left.left != node.left
      requires node.left.right == null || node.left.right != node.left
      requires node.left.right != node
      requires node.right != node.left
      requires node.left.BucketValid()
      modifies node, node.left
      ensures root == old(node.left)
      ensures root.key == old(node.left.key) && root.priority == old(node.left.priority)
      ensures root.items == old(node.left.items) && root.count == old(node.left.count)
      ensures root.add == old(node.left.add) && root.localAdd == old(node.left.localAdd)
      ensures node.priority == old(node.priority)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.add == old(node.add) && node.localAdd == old(node.localAdd)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.BucketValid() && node.CacheValid()
      ensures root.BucketValid() && root.CacheValid()
    {
      var pivot := node.left;
      node.left := pivot.right;
      pivot.right := node;
      this.Pull(node);
      this.Pull(pivot);
      root := pivot;
    }

    method RotateLeft(node: QueryNode) returns (root: QueryNode)
      requires node.BucketValid()
      requires node.right != null
      requires node.left != node && node.right != node
      requires node.right.priority > node.priority
      requires node.add == 0
      requires node.right.add == 0
      requires node.right.right != node.right
      requires node.right.left == null || node.right.left != node.right
      requires node.right.left != node
      requires node.left != node.right
      requires node.right.BucketValid()
      modifies node, node.right
      ensures root == old(node.right)
      ensures root.key == old(node.right.key) && root.priority == old(node.right.priority)
      ensures root.items == old(node.right.items) && root.count == old(node.right.count)
      ensures root.add == old(node.right.add) && root.localAdd == old(node.right.localAdd)
      ensures node.priority == old(node.priority)
      ensures node.items == old(node.items) && node.count == old(node.count)
      ensures node.add == old(node.add) && node.localAdd == old(node.localAdd)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.BucketValid() && node.CacheValid()
      ensures root.BucketValid() && root.CacheValid()
    {
      var pivot := node.right;
      node.right := pivot.left;
      pivot.left := node;
      this.Pull(node);
      this.Pull(pivot);
      root := pivot;
    }

    method {:isolate_assertions} RotateRightOwned(node: QueryNode, ghost shape: QueryShape)
        returns (root: QueryNode, ghost rotated: QueryShape)
      requires shape.QueryBranch? && shape.node == node && shape.left.QueryBranch?
      requires node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(shape.right)
      requires node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right)
      requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
      requires ShapeValid(shape.left) && ShapeValid(shape.right)
      requires ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      requires node.add == 0 && shape.left.node.add == 0
      requires shape.left.node.priority > node.priority
      modifies node, node.left
      ensures rotated == QueryBranch(shape.left.node, shape.left.left,
        QueryBranch(node, shape.left.right, shape.right))
      ensures ShapeRoot(rotated) == root
      ensures ShapeNodes(rotated) == ShapeNodes(shape)
      ensures ShapeValid(rotated) && ShapeOrdered(rotated)
      ensures ShapeOwned(rotated) && ShapeBucketsValid(rotated)
      ensures root.add == 0 && node.add == 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures forall key: int ::
        ShapeAccumulatedAdd(rotated, key) == old(ShapeAccumulatedAdd(shape, key))
    {
      ghost var left := shape.left;
      ghost var a := left.left;
      ghost var b := left.right;
      ghost var c := shape.right;
      var pivot := left.node;
      assert node.left == pivot;
      assert ShapeValid(a) && ShapeValid(b) && ShapeValid(c);
      assert ShapeOrdered(a) && ShapeOrdered(b) && ShapeOrdered(c);
      assert ShapeNodes(a) * {node, pivot} == {};
      assert ShapeNodes(b) * {node, pivot} == {};
      assert ShapeNodes(c) * {node, pivot} == {};
      assert ShapeNodes(a) <= ShapeNodes(shape);
      assert ShapeNodes(b) <= ShapeNodes(shape);
      assert ShapeNodes(c) <= ShapeNodes(shape);
      assert forall n: QueryNode :: n in ShapeNodes(a) + ShapeNodes(b) + ShapeNodes(c) ==>
        allocated(n);
      root := this.RotateRight(node);
      rotated := QueryBranch(pivot, a, QueryBranch(node, b, c));
      assert unchanged(ShapeNodes(a));
      assert unchanged(ShapeNodes(b));
      assert unchanged(ShapeNodes(c));
      assert ShapeValid(a) && ShapeValid(b) && ShapeValid(c);
      assert ShapeOrdered(a) && ShapeOrdered(b) && ShapeOrdered(c);
      assert ShapeValid(rotated);
      assert ShapeOrdered(rotated);
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items);
      assert ShapeOwned(rotated);
      forall n: QueryNode | n in ShapeNodes(rotated)
        ensures n.BucketValid()
      {
        assert n in ShapeNodes(shape);
        if n != node && n != pivot {
          assert n.items == old(n.items);
          assert n.BucketValid() == old(n.BucketValid());
        }
      }
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.add == old(n.add) && n.localAdd == old(n.localAdd);
      forall key: int
        ensures ShapeAccumulatedAdd(rotated, key) == old(ShapeAccumulatedAdd(shape, key))
      {
        ShapeRotateRightPreservesAdd(shape, key);
      }
    }

    method {:isolate_assertions} RotateLeftOwned(node: QueryNode, ghost shape: QueryShape)
        returns (root: QueryNode, ghost rotated: QueryShape)
      requires shape.QueryBranch? && shape.node == node && shape.right.QueryBranch?
      requires node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(shape.right)
      requires node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right)
      requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
      requires ShapeValid(shape.left) && ShapeValid(shape.right)
      requires ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      requires node.add == 0 && shape.right.node.add == 0
      requires shape.right.node.priority > node.priority
      modifies node, node.right
      ensures rotated == QueryBranch(shape.right.node,
        QueryBranch(node, shape.left, shape.right.left), shape.right.right)
      ensures ShapeRoot(rotated) == root
      ensures ShapeNodes(rotated) == ShapeNodes(shape)
      ensures ShapeValid(rotated) && ShapeOrdered(rotated)
      ensures ShapeOwned(rotated) && ShapeBucketsValid(rotated)
      ensures root.add == 0 && node.add == 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures forall key: int ::
        ShapeAccumulatedAdd(rotated, key) == old(ShapeAccumulatedAdd(shape, key))
    {
      ghost var right := shape.right;
      ghost var a := shape.left;
      ghost var b := right.left;
      ghost var c := right.right;
      var pivot := right.node;
      assert node.right == pivot;
      assert ShapeValid(a) && ShapeValid(b) && ShapeValid(c);
      assert ShapeOrdered(a) && ShapeOrdered(b) && ShapeOrdered(c);
      assert ShapeNodes(a) * {node, pivot} == {};
      assert ShapeNodes(b) * {node, pivot} == {};
      assert ShapeNodes(c) * {node, pivot} == {};
      assert ShapeNodes(a) <= ShapeNodes(shape);
      assert ShapeNodes(b) <= ShapeNodes(shape);
      assert ShapeNodes(c) <= ShapeNodes(shape);
      assert forall n: QueryNode :: n in ShapeNodes(a) + ShapeNodes(b) + ShapeNodes(c) ==>
        allocated(n);
      root := this.RotateLeft(node);
      rotated := QueryBranch(pivot, QueryBranch(node, a, b), c);
      assert unchanged(ShapeNodes(a));
      assert unchanged(ShapeNodes(b));
      assert unchanged(ShapeNodes(c));
      assert ShapeValid(a) && ShapeValid(b) && ShapeValid(c);
      assert ShapeOrdered(a) && ShapeOrdered(b) && ShapeOrdered(c);
      assert ShapeValid(rotated);
      assert ShapeOrdered(rotated);
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items);
      assert ShapeOwned(rotated);
      forall n: QueryNode | n in ShapeNodes(rotated)
        ensures n.BucketValid()
      {
        assert n in ShapeNodes(shape);
        if n != node && n != pivot {
          assert n.items == old(n.items);
          assert n.BucketValid() == old(n.BucketValid());
        }
      }
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.add == old(n.add) && n.localAdd == old(n.localAdd);
      forall key: int
        ensures ShapeAccumulatedAdd(rotated, key) == old(ShapeAccumulatedAdd(shape, key))
      {
        ShapeRotateLeftPreservesAdd(shape, key);
      }
    }

    method {:isolate_assertions} RebalanceAfterInsertOwned(node: QueryNode,
        isLeft: bool, ghost shape: QueryShape)
        returns (root: QueryNode, ghost resultShape: QueryShape)
      requires shape.QueryBranch? && shape.node == node
      requires node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(shape.right)
      requires node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right)
      requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
      requires ShapeValid(shape.left) && ShapeValid(shape.right)
      requires ShapeOrdered(shape) && ShapeOwned(shape) && ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      requires node.add == 0
      requires isLeft && node.left != null && node.left.priority > node.priority ==>
        node.left.add == 0
      requires !isLeft && node.right != null && node.right.priority > node.priority ==>
        node.right.add == 0
      modifies node, node.left, node.right
      ensures ShapeRoot(resultShape) == root
      ensures ShapeNodes(resultShape) == ShapeNodes(shape)
      ensures root == node ||
        (isLeft && root == old(node.left)) || (!isLeft && root == old(node.right))
      ensures root != node ==> root.priority > node.priority
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape)
      ensures ShapeOwned(resultShape) && ShapeBucketsValid(resultShape)
      ensures root.add == 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures old(ShapeHeapRebalanceReady(shape, isLeft)) ==> ShapeHeapOrdered(resultShape)
      ensures forall key: int ::
        ShapeAccumulatedAdd(resultShape, key) == old(ShapeAccumulatedAdd(shape, key))
    {
      label Entry:
      if isLeft && node.left != null && node.left.priority > node.priority {
        assert shape.left.QueryBranch?;
        root, resultShape := this.RotateRightOwned(node, shape);
      } else if !isLeft && node.right != null && node.right.priority > node.priority {
        assert shape.right.QueryBranch?;
        root, resultShape := this.RotateLeftOwned(node, shape);
      } else {
        assert ShapeNodes(shape.left) * {node} == {};
        assert ShapeNodes(shape.right) * {node} == {};
        assert ShapeNodes(shape.left) <= ShapeNodes(shape);
        assert ShapeNodes(shape.right) <= ShapeNodes(shape);
        assert forall n: QueryNode :: n in ShapeNodes(shape.left) + ShapeNodes(shape.right) ==>
          allocated(n);
        this.Pull(node);
        root := node;
        resultShape := shape;
        assert unchanged(ShapeNodes(shape.left));
        assert unchanged(ShapeNodes(shape.right));
        assert ShapeValid(shape.left) && ShapeValid(shape.right);
        assert ShapeOrdered(shape.left) && ShapeOrdered(shape.right);
        assert ShapeValid(shape) && ShapeOrdered(shape);
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items);
        assert ShapeOwned(shape);
        assert ShapeBucketsValid(shape);
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
          n.add == old(n.add) && n.localAdd == old(n.localAdd);
        forall key: int
          ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key))
        {
          ShapeAccumulatedAddFramed(shape, key);
        }
      }
      if old@Entry(ShapeHeapRebalanceReady(shape, isLeft)) {
        assert ShapeNodes(shape.left) <= ShapeNodes(shape);
        assert ShapeNodes(shape.right) <= ShapeNodes(shape);
        ShapeHeapOrderedFramed@Entry(shape.left);
        ShapeHeapOrderedFramed@Entry(shape.right);
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
          n.priority == old@Entry(n.priority);
        assert ShapeHeapRebalanceReady(shape, isLeft);
        if isLeft && shape.left.QueryBranch? && shape.left.node.priority > node.priority {
          ShapeHeapRotateRight(shape);
        } else if !isLeft && shape.right.QueryBranch? && shape.right.node.priority > node.priority {
          ShapeHeapRotateLeft(shape);
        }
      }
    }

    method {:isolate_assertions} LinkChildAndRebalanceOwned(node: QueryNode, isLeft: bool,
        child: QueryNode, ghost joined: QueryShape)
        returns (root: QueryNode, ghost resultShape: QueryShape)
      requires joined.QueryBranch? && joined.node == node
      requires ShapeRoot(if isLeft then joined.left else joined.right) == child
      requires ShapeValid(joined.left) && ShapeValid(joined.right)
      requires ShapeOrdered(joined) && ShapeOwned(joined) && ShapeBucketsValid(joined)
      requires node !in ShapeNodes(joined.left) && node !in ShapeNodes(joined.right)
      requires ShapeNodes(joined.left) * ShapeNodes(joined.right) == {}
      requires forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n)
      requires node.add == 0 && child.add == 0
      requires isLeft ==> node.right == ShapeRoot(joined.right)
      requires !isLeft ==> node.left == ShapeRoot(joined.left)
      modifies ShapeNodes(joined)
      ensures ShapeRoot(resultShape) == root
      ensures ShapeNodes(resultShape) == ShapeNodes(joined)
      ensures root == node || root == child
      ensures root != node ==> root.priority > node.priority
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape)
      ensures ShapeOwned(resultShape) && ShapeBucketsValid(resultShape)
      ensures root.add == 0
      ensures forall n: QueryNode :: n in ShapeNodes(joined) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures old(ShapeHeapRebalanceReady(joined, isLeft)) ==> ShapeHeapOrdered(resultShape)
      ensures forall k: int ::
        ShapeAccumulatedAdd(resultShape, k) == old(ShapeAccumulatedAdd(joined, k))
    {
      label Entry:
      if isLeft {
        node.left := child;
      } else {
        node.right := child;
      }
      assert forall n: QueryNode :: n in ShapeNodes(joined) ==>
        n.add == old@Entry(n.add) && n.localAdd == old@Entry(n.localAdd);
      forall k: int
        ensures ShapeAccumulatedAdd(joined, k) == old@Entry(ShapeAccumulatedAdd(joined, k))
      {
        ShapeAccumulatedAddFramed@Entry(joined, k);
      }
      assert forall n: QueryNode :: n in ShapeNodes(joined) ==>
        n.items == old@Entry(n.items) && n.count == old@Entry(n.count) &&
        n.priority == old@Entry(n.priority);
      assert node.left == ShapeRoot(joined.left) && node.right == ShapeRoot(joined.right);
      assert node.left != null ==> node.left in ShapeNodes(joined.left);
      assert node.right != null ==> node.right in ShapeNodes(joined.right);
      assert ShapeNodes(joined.left) <= ShapeNodes(joined) && ShapeNodes(joined.right) <= ShapeNodes(joined);
      if old@Entry(ShapeHeapRebalanceReady(joined, isLeft)) {
        ShapeHeapOrderedFramed@Entry(joined.left);
        ShapeHeapOrderedFramed@Entry(joined.right);
        assert ShapeHeapRebalanceReady(joined, isLeft);
      }
      label Linked:
      root, resultShape := this.RebalanceAfterInsertOwned(node, isLeft, joined);
      forall n: QueryNode | n in ShapeNodes(joined)
        ensures n.items[..n.count] == old(n.items[..n.count])
      {
        assert n.items[..n.count] == old@Linked(n.items[..n.count]);
        assert old@Linked(n.items[..n.count]) == old(n.items[..n.count]);
      }
    }

  }
}
