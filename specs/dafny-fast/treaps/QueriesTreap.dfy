include "QueryTreapUpdate.dfy"

module FastQueriesTreap refines FastQueryTreapUpdate {
  lemma QueryIdsConcatAssociate(a: seq<int>, b: seq<int>, c: seq<int>, d: seq<int>)
    ensures (a + b + c) + d == a + (b + c + d)
  {
  }

  class QueriesTreap ... {
    method AccumulatedAddAtKey(key: int) returns (accumulated: int)
      requires exists shape: QueryShape :: ShapeLinked(shape) && ShapeRoot(shape) == this.root
      ensures forall shape: QueryShape :: ShapeLinked(shape) && ShapeRoot(shape) == this.root ==>
        accumulated == ShapeAccumulatedAdd(shape, key)
    {
      ghost var original: QueryShape :| ShapeLinked(original) && ShapeRoot(original) == this.root;
      ghost var current := original;
      var node := this.root;
      accumulated := 0;
      while node != null
        invariant ShapeLinked(current) && ShapeRoot(current) == node
        invariant ShapeLinked(original) && ShapeRoot(original) == this.root
        invariant accumulated + ShapeAccumulatedAdd(current, key) == ShapeAccumulatedAdd(original, key)
        decreases current
      {
        accumulated := accumulated + node.add;
        if key == node.key {
          accumulated := accumulated + node.localAdd;
          break;
        } else if key < node.key {
          node := node.left;
          current := current.left;
        } else {
          node := node.right;
          current := current.right;
        }
      }
      assert accumulated == ShapeAccumulatedAdd(original, key);
      forall shape: QueryShape | ShapeLinked(shape) && ShapeRoot(shape) == this.root
        ensures accumulated == ShapeAccumulatedAdd(shape, key)
      {
        ShapeAccumulatedAddSame(original, shape, key);
      }
    }

    method AppendScratch(id: int)
      requires this.used <= this.scratch.Length
      modifies this, this.scratch
      ensures this.used <= this.scratch.Length
      ensures this.root == old(this.root)
      ensures this.scratch == old(this.scratch) || fresh(this.scratch)
      ensures this.scratch[..this.used] == old(this.scratch[..this.used]) + [id]
    {
      if this.used == this.scratch.Length {
        var expanded := new int[2 * this.scratch.Length + 1];
        var copyIndex := 0;
        while copyIndex < this.used
          modifies expanded
          invariant 0 <= copyIndex <= this.used
          invariant this.used <= this.scratch.Length
          invariant expanded.Length == 2 * this.scratch.Length + 1
          invariant expanded[..copyIndex] == this.scratch[..copyIndex]
        {
          expanded[copyIndex] := this.scratch[copyIndex];
          copyIndex := copyIndex + 1;
        }
        this.scratch := expanded;
      }
      this.scratch[this.used] := id;
      this.used := this.used + 1;
    }

    method {:isolate_assertions} CollectBucket(node: QueryNode, value: int, cutoff: int,
        accumulated: int)
      requires node.BucketValid() && allocated(node)
      requires this.used <= this.scratch.Length
      modifies this, this.scratch
      ensures this.used <= this.scratch.Length
      ensures this.root == old(this.root)
      ensures node.BucketValid()
      ensures this.scratch == old(this.scratch) || fresh(this.scratch)
      ensures this.scratch[..this.used] ==
        old(this.scratch[..this.used]) +
        old(BucketMatchIds(node.items[..node.count], value, cutoff, accumulated))
    {
      var index := 0;
      ghost var prefix := this.scratch[..this.used];
      while index < node.count
        invariant 0 <= index <= node.count
        invariant this.used <= this.scratch.Length
        invariant this.root == old(this.root)
        invariant node.BucketValid()
        invariant this.scratch == old(this.scratch) || fresh(this.scratch)
        invariant this.scratch[..this.used] == prefix +
          BucketMatchIds(node.items[..index], value, cutoff, accumulated)
      {
        var item := node.items[index];
        ghost var before := this.scratch[..this.used];
        if item.maxCap >= value && item.baseScore + accumulated > cutoff {
          this.AppendScratch(item.id);
          assert this.scratch[..this.used] == before + [item.id];
        } else {
          assert this.scratch[..this.used] == before;
        }
        BucketMatchIdsAppend(node.items[..index], item, value, cutoff, accumulated);
        assert node.items[..index + 1] == node.items[..index] + [item];
        assert this.scratch[..this.used] == prefix +
          BucketMatchIds(node.items[..index + 1], value, cutoff, accumulated);
        index := index + 1;
      }
    }

    method {:isolate_assertions} CollectInto(node: QueryNode?, value: int, cutoff: int,
        accumulated: int, ghost shape: QueryShape := QueryEmpty)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      requires this.used <= this.scratch.Length
      modifies this, this.scratch
      decreases shape
      ensures this.used <= this.scratch.Length
      ensures this.root == old(this.root)
      ensures ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
      ensures this.scratch == old(this.scratch) || fresh(this.scratch)
      ensures this.scratch[..this.used] ==
        old(this.scratch[..this.used]) + old(ShapeMatchIds(shape, value, cutoff, accumulated))
    {
      if node == null { return; }
      assert shape.QueryBranch? && shape.node == node;
      if node.subtreeCap < value || node.subtreeMax + accumulated <= cutoff {
        ShapePrunes(shape, value, cutoff, accumulated);
        ShapeNoMatchIds(shape, value, cutoff, accumulated);
        return;
      }
      var childAdd := accumulated + node.add;
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      assert forall n: QueryNode :: n in ShapeNodes(shape.left) ==> allocated(n);
      ghost var before := this.scratch[..this.used];
      ghost var wanted := ShapeMatchIds(shape, value, cutoff, accumulated);
      ghost var leftIds := ShapeMatchIds(shape.left, value, cutoff, childAdd);
      label BeforeLeft:
      this.CollectInto(node.left, value, cutoff, childAdd, shape.left);
      assert unchanged@BeforeLeft(ShapeNodes(shape));
      assert unchanged@BeforeLeft(ShapeArrays(shape));
      ShapeMatchIdsFramed@BeforeLeft(shape, value, cutoff, accumulated);
      ShapeMatchIdsFramed@BeforeLeft(shape.left, value, cutoff, childAdd);
      assert ShapeMatchIds(shape.left, value, cutoff, childAdd) == leftIds;
      assert ShapeMatchIds(shape, value, cutoff, accumulated) == wanted;
      if node.key <= value {
        ghost var bucketIds :=
          BucketMatchIds(node.items[..node.count], value, cutoff, childAdd + node.localAdd);
        ghost var rightIds := ShapeMatchIds(shape.right, value, cutoff, childAdd);
        label BeforeBucket:
        this.CollectBucket(node, value, cutoff, childAdd + node.localAdd);
        assert this.scratch[..this.used] == before + leftIds + bucketIds;
        assert forall n: QueryNode :: n in ShapeNodes(shape.right) ==> allocated(n);
        ShapeMatchIdsFramed@BeforeBucket(shape.right, value, cutoff, childAdd);
        this.CollectInto(node.right, value, cutoff, childAdd, shape.right);
        assert this.scratch[..this.used] == (before + leftIds + bucketIds) + rightIds;
        assert unchanged@BeforeBucket(ShapeNodes(shape));
        assert unchanged@BeforeBucket(ShapeArrays(shape));
        ShapeMatchIdsFramed@BeforeBucket(shape, value, cutoff, accumulated);
        ShapeMatchIdsFramed@BeforeBucket(shape.left, value, cutoff, childAdd);
        ShapeMatchIdsFramed@BeforeBucket(shape.right, value, cutoff, childAdd);
        assert ShapeMatchIds(shape, value, cutoff, accumulated) == wanted;
        assert wanted == leftIds + bucketIds + rightIds;
        QueryIdsConcatAssociate(before, leftIds, bucketIds, rightIds);
        assert this.scratch[..this.used] == before + wanted;
      } else {
        ShapeAboveHasNoMatch(shape.right, value, cutoff, childAdd);
        ShapeNoMatchIds(shape.right, value, cutoff, childAdd);
        assert wanted == leftIds;
        assert this.scratch[..this.used] == before + leftIds;
      }
    }

    method CollectForValue(value: int, cutoff: int, ghost shape: QueryShape := QueryEmpty)
        returns (ids: seq<int>)
      requires ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies this, this.scratch
      ensures this.root == old(this.root)
      ensures ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
      ensures this.scratch == old(this.scratch) || fresh(this.scratch)
      ensures ids == old(ShapeMatchIds(shape, value, cutoff, 0))
    {
      ghost var wanted := ShapeMatchIds(shape, value, cutoff, 0);
      label BeforeReset:
      this.used := 0;
      assert unchanged@BeforeReset(ShapeNodes(shape), ShapeArrays(shape));
      ShapeMatchIdsFramed@BeforeReset(shape, value, cutoff, 0);
      assert ShapeMatchIds(shape, value, cutoff, 0) == wanted;
      this.CollectInto(this.root, value, cutoff, 0, shape);
      ids := this.scratch[..this.used];
      assert ids == wanted;
    }
  }

  class OwnedQueriesTreap {
    var tree: QueriesTreap
    ghost var shape: QueryShape

    ghost predicate Valid()
      reads this, this.tree, ShapeNodes(this.shape), ShapeArrays(this.shape)
    {
      ShapeRoot(this.shape) == this.tree.root &&
      ShapeValid(this.shape) && ShapeOrdered(this.shape) && ShapeOwned(this.shape) &&
      ShapeBucketsValid(this.shape) && ShapeHeapOrdered(this.shape) &&
      (forall n: QueryNode :: n in ShapeNodes(this.shape) ==> n.count > 0)
    }

    constructor(capacity: nat)
      ensures this.Valid()
      ensures this.tree.root == null && this.shape == QueryEmpty
      ensures fresh(this.tree) && fresh(this.tree.scratch)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
    {
      this.tree := new QueriesTreap(capacity);
      this.shape := QueryEmpty;
    }

    method {:isolate_assertions} Add(key: int, id: int, effective: int, maxCap: int) returns (target: QueryNode)
      requires this.Valid()
      requires forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      modifies this, this.tree, ShapeNodes(this.shape), ShapeArrays(this.shape)
      ensures this.Valid() && this.tree == old(this.tree)
      ensures this.tree.scratch == old(this.tree.scratch)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      ensures target in ShapeNodes(this.shape) && target.key == key
      ensures target.items[target.count - 1].id == id
      ensures target.items[target.count - 1].maxCap == maxCap
      ensures target.items[target.count - 1].baseScore +
        ShapeAccumulatedAdd(this.shape, key) == effective
      ensures ShapeNodes(this.shape) == ShapeNodes(old(this.shape)) + {target}
      ensures fresh(ShapeNodes(this.shape) - ShapeNodes(old(this.shape)))
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==>
        n.items in old(ShapeArrays(this.shape)) || fresh(n.items)
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) ==> n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) && n != target ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures target in ShapeNodes(old(this.shape)) ==>
        target.count == old(target.count) + 1 &&
        target.items[..old(target.count)] == old(target.items[..target.count])
      ensures target !in ShapeNodes(old(this.shape)) ==> target.count == 1
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) ==>
        ShapeAccumulatedAdd(this.shape, n.key) == old(ShapeAccumulatedAdd(this.shape, n.key))
    {
      var inserted, count, newShape :=
        this.tree.AddOwned(key, id, effective, maxCap, this.shape);
      label BeforeShape:
      this.shape := newShape;
      ShapeHeapOrderedFramed@BeforeShape(newShape);
      ShapeAccumulatedAddFramed@BeforeShape(newShape, key);
      forall n: QueryNode | n in ShapeNodes(old(this.shape))
        ensures ShapeAccumulatedAdd(newShape, n.key) == old(ShapeAccumulatedAdd(this.shape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforeShape(newShape, n.key);
      }
      target := inserted;
    }

    method Remove(key: int, id: int)
      requires this.Valid()
      requires forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      modifies this, this.tree, ShapeNodes(this.shape), ShapeArrays(this.shape)
      ensures this.Valid() && this.tree == old(this.tree)
      ensures this.tree.scratch == old(this.tree.scratch)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      ensures ShapeNodes(this.shape) <= ShapeNodes(old(this.shape))
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) ==>
        n.items == old(n.items) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) && n.key != key ==>
        n in ShapeNodes(this.shape) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(old(this.shape)) && n.key == key ==>
        ((n in ShapeNodes(this.shape)) <==> n.count > 0) &&
        RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==>
        ShapeAccumulatedAdd(this.shape, n.key) == old(ShapeAccumulatedAdd(this.shape, n.key))
    {
      var newRoot, newShape := this.tree.RemoveAtOwned(this.tree.root, key, id, this.shape);
      label BeforeRoot:
      this.tree.root := newRoot;
      this.shape := newShape;
      ShapeHeapOrderedFramed@BeforeRoot(newShape);
      forall n: QueryNode | n in ShapeNodes(newShape)
        ensures ShapeAccumulatedAdd(newShape, n.key) == old(ShapeAccumulatedAdd(this.shape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforeRoot(newShape, n.key);
      }
    }

    method RangeAddKeysGreaterThan(key: int, delta: int)
      requires this.Valid()
      requires forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      modifies this, this.tree, ShapeNodes(this.shape)
      ensures this.Valid() && this.tree == old(this.tree)
      ensures this.tree.scratch == old(this.tree.scratch)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      ensures ShapeNodes(this.shape) == ShapeNodes(old(this.shape))
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==>
        ShapeAccumulatedAdd(this.shape, n.key) ==
          old(ShapeAccumulatedAdd(this.shape, n.key)) + (if key < n.key then delta else 0)
    {
      ghost var newShape := this.tree.RangeAddKeysGreaterThanOwned(key, delta, this.shape);
      label BeforeShape:
      this.shape := newShape;
      ShapeHeapOrderedFramed@BeforeShape(newShape);
      forall n: QueryNode | n in ShapeNodes(newShape)
        ensures ShapeAccumulatedAdd(newShape, n.key) ==
          old(ShapeAccumulatedAdd(this.shape, n.key)) + (if key < n.key then delta else 0)
      {
        ShapeAccumulatedAddFramed@BeforeShape(newShape, n.key);
      }
    }

    method CollectForValue(value: int, cutoff: int) returns (ids: seq<int>)
      requires this.Valid()
      requires forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      modifies this.tree, this.tree.scratch
      ensures this.Valid()
      ensures this.tree.scratch == old(this.tree.scratch) || fresh(this.tree.scratch)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      ensures ids == old(ShapeMatchIds(this.shape, value, cutoff, 0))
    {
      label BeforeCollect:
      ids := this.tree.CollectForValue(value, cutoff, this.shape);
      ShapeHeapOrderedFramed@BeforeCollect(this.shape);
    }
  }
}
