include "QueryTreapInsertRotations.dfy"

module FastQueryTreapUpdate refines FastQueryTreapInsertRotations {
  class QueriesTreap ... {
    method {:isolate_assertions} RemoveAtKeyOwned(node: QueryNode, id: int, ghost shape: QueryShape)
        returns (root: QueryNode?, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      requires node.add == 0
      modifies ShapeNodes(shape), ShapeArrays(shape)
      ensures ShapeRoot(resultShape) == root
      ensures ShapeNodes(resultShape) <= ShapeNodes(shape)
      ensures ShapeNodes(shape) - ShapeNodes(resultShape) <= {node}
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape)
      ensures ShapeBucketsValid(resultShape) && ShapeHeapOrdered(resultShape)
      ensures ShapeOwned(shape) && ShapeBucketsValid(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != node ==>
        n.count == old(n.count) && n.items[..n.count] == old(n.items[..n.count])
      ensures (node in ShapeNodes(resultShape)) <==> node.count > 0
      ensures RemovedFrom(old(node.items[..node.count]), node.items[..node.count], id)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
    {
      assert shape.QueryBranch? && shape.node == node;
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      assert node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right);
      assert forall n: QueryNode :: n in ShapeNodes(shape) && n != node ==>
        n.items != node.items;
      label Entry:
      ghost var before := node.items[..node.count];
      node.Delete(id);
      assert RemovedFrom(before, node.items[..node.count], id);
      assert unchanged@Entry(ShapeNodes(shape.left));
      assert unchanged@Entry(ShapeNodes(shape.right));
      assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.priority == old(n.priority);
      assert forall n: QueryNode :: n in ShapeNodes(shape) && n != node ==>
        n.count == old(n.count) && n.items[..n.count] == old(n.items[..n.count]);
      assert ShapeOwned(shape);
      assert ShapeBucketsValid(shape);
      ShapeHeapOrderedFramed@Entry(shape);
      if node.count == 0 {
        ShapeChildrenArraysDisjoint(shape);
        assert ShapeOwned(shape.left) && ShapeOwned(shape.right);
        assert forall a: QueryNode, b: QueryNode ::
          (a in ShapeNodes(shape.left) && b in ShapeNodes(shape.right)) ==> a.key < b.key;
        assert ShapeHeapOrdered(shape.left) && ShapeHeapOrdered(shape.right);
        forall n: QueryNode | n in ShapeNodes(shape.left)
          ensures ShapeAccumulatedAdd(shape.left, n.key) ==
            old@Entry(ShapeAccumulatedAdd(shape.left, n.key))
        {
          ShapeAccumulatedAddFramed@Entry(shape.left, n.key);
        }
        forall n: QueryNode | n in ShapeNodes(shape.right)
          ensures ShapeAccumulatedAdd(shape.right, n.key) ==
            old@Entry(ShapeAccumulatedAdd(shape.right, n.key))
        {
          ShapeAccumulatedAddFramed@Entry(shape.right, n.key);
        }
        label BeforeMerge:
        var m, j := this.MergeOwned(node.left, node.right, shape.left, shape.right);
        root := m;
        resultShape := j;
        forall n: QueryNode | n in ShapeNodes(resultShape)
          ensures ShapeAccumulatedAdd(resultShape, n.key) ==
            old@Entry(ShapeAccumulatedAdd(shape, n.key))
        {
          if n in ShapeNodes(shape.left) {
            assert n.key < node.key;
            assert old@Entry(ShapeAccumulatedAdd(shape, n.key)) ==
              old@Entry(ShapeAccumulatedAdd(shape.left, n.key));
          } else {
            assert n in ShapeNodes(shape.right) && node.key < n.key;
            assert old@Entry(ShapeAccumulatedAdd(shape, n.key)) ==
              old@Entry(ShapeAccumulatedAdd(shape.right, n.key));
          }
        }
        assert ShapeOwned(shape);
        assert ShapeBucketsValid(shape);
      } else {
        assert node.left != node && node.right != node;
        this.Pull(node);
        root := node;
        resultShape := shape;
        assert ShapeValid(shape) && ShapeOrdered(shape);
        assert ShapeOwned(shape) && ShapeBucketsValid(shape);
        ShapeHeapOrderedFramed@Entry(shape);
        forall n: QueryNode | n in ShapeNodes(shape)
          ensures ShapeAccumulatedAdd(shape, n.key) == old@Entry(ShapeAccumulatedAdd(shape, n.key))
        {
          ShapeAccumulatedAddFramed@Entry(shape, n.key);
        }
      }
    }

    method {:isolate_assertions} RemoveAtOwned(node: QueryNode?, key: int, id: int,
        ghost shape: QueryShape)
        returns (root: QueryNode?, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      modifies ShapeNodes(shape), ShapeArrays(shape)
      decreases shape
      ensures ShapeRoot(resultShape) == root
      ensures ShapeNodes(resultShape) <= ShapeNodes(shape)
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape)
      ensures ShapeBucketsValid(resultShape) && ShapeHeapOrdered(resultShape)
      ensures ShapeOwned(shape) && ShapeBucketsValid(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n.key != key ==>
        n in ShapeNodes(resultShape) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n.key == key ==>
        ((n in ShapeNodes(resultShape)) <==> n.count > 0) &&
        RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
    {
      if node == null {
        root := null;
        resultShape := QueryEmpty;
        return;
      }
      assert shape.QueryBranch? && shape.node == node;
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      this.PushOwned(node, shape);
      label AfterPush:
      forall n: QueryNode | n in ShapeNodes(shape)
        ensures ShapeAccumulatedAdd(shape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      {
        if n.key < node.key {
          assert n in ShapeNodes(shape.left);
          assert shape.left.QueryBranch?;
        } else if n.key > node.key {
          assert n in ShapeNodes(shape.right);
          assert shape.right.QueryBranch?;
        }
      }
      if key == node.key {
        root, resultShape := this.RemoveAtKeyOwned(node, id, shape);
        assert forall n: QueryNode :: n in ShapeNodes(shape) && n != node ==> n.key != key;
        forall n: QueryNode | n in ShapeNodes(shape) && n.key == key
          ensures ((n in ShapeNodes(resultShape)) <==> n.count > 0) &&
            RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)
        {
          assert n == node;
        }
        forall n: QueryNode | n in ShapeNodes(resultShape)
          ensures ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
        {
        }
      } else if key < node.key {
        label BeforeChild:
        var child, childShape := this.RemoveAtOwned(node.left, key, id, shape.left);
        assert unchanged@BeforeChild(ShapeNodes(shape.right) + {node});
        assert forall n: QueryNode :: n in ShapeNodes(shape.right) + {node} ==>
          n.items !in old@BeforeChild(ShapeArrays(shape.left));
        assert ShapeNodes(childShape) <= ShapeNodes(shape.left);
        assert forall n: QueryNode :: n in ShapeNodes(shape.left) ==> n.priority == old@BeforeChild(n.priority);
        assert ShapeOwned(shape) && ShapeBucketsValid(shape);
        ShapeHeapOrderedFramed@BeforeChild(shape.left);
        ShapeHeapOrderedFramed@BeforeChild(shape.right);
        ShapeRootInNodes(childShape);
        ShapeHeapPriorityBound(shape.left, node.priority);
        ghost var joined := QueryBranch(node, childShape, shape.right);
        assert ShapeValid(joined.left) && ShapeValid(joined.right);
        assert ShapeOrdered(joined) && ShapeOwned(joined) && ShapeBucketsValid(joined);
        assert ShapeHeapOrdered(joined);
        assert forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n);
        forall n: QueryNode | n in ShapeNodes(shape.right)
          ensures ShapeAccumulatedAdd(shape.right, n.key) ==
            old@BeforeChild(ShapeAccumulatedAdd(shape.right, n.key))
        {
          ShapeAccumulatedAddFramed@BeforeChild(shape.right, n.key);
        }
        label BeforeLink:
        this.LinkMergeChildOwned(node, true, child, joined);
        root := node;
        resultShape := joined;
        assert ShapeNodes(joined) <= ShapeNodes(shape);
        forall n: QueryNode | n in ShapeNodes(shape) && n.key == key
          ensures ((n in ShapeNodes(resultShape)) <==> n.count > 0) &&
            RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)
        {
          assert n in ShapeNodes(shape.left);
          assert (n in ShapeNodes(joined)) <==> (n in ShapeNodes(childShape));
          assert old@BeforeChild(n.items[..n.count]) == old(n.items[..n.count]);
        }
        forall n: QueryNode | n in ShapeNodes(joined)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
        {
          assert old@BeforeChild(node.add) == 0 && old@BeforeLink(node.add) == 0;
          assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) == old(ShapeAccumulatedAdd(shape, n.key));
          if n in ShapeNodes(childShape) {
            assert n.key < node.key;
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) ==
              old@BeforeChild(node.add) + old@BeforeChild(ShapeAccumulatedAdd(shape.left, n.key));
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) ==
              old@BeforeLink(node.add) + old@BeforeLink(ShapeAccumulatedAdd(childShape, n.key));
            assert old@BeforeLink(ShapeAccumulatedAdd(childShape, n.key)) ==
              old@BeforeChild(ShapeAccumulatedAdd(shape.left, n.key));
          } else if n == node {
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) == old@BeforeChild(node.add) + old@BeforeChild(node.localAdd);
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) == old@BeforeLink(node.add) + old@BeforeLink(node.localAdd);
            assert old@BeforeLink(node.localAdd) == old@BeforeChild(node.localAdd);
          } else {
            assert n in ShapeNodes(shape.right) && node.key < n.key;
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) ==
              old@BeforeLink(node.add) + old@BeforeLink(ShapeAccumulatedAdd(shape.right, n.key));
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) ==
              old@BeforeChild(node.add) + old@BeforeChild(ShapeAccumulatedAdd(shape.right, n.key));
          }
        }
      } else {
        label BeforeChild:
        var child, childShape := this.RemoveAtOwned(node.right, key, id, shape.right);
        assert unchanged@BeforeChild(ShapeNodes(shape.left) + {node});
        assert forall n: QueryNode :: n in ShapeNodes(shape.left) + {node} ==>
          n.items !in old@BeforeChild(ShapeArrays(shape.right));
        assert ShapeNodes(childShape) <= ShapeNodes(shape.right);
        assert forall n: QueryNode :: n in ShapeNodes(shape.right) ==> n.priority == old@BeforeChild(n.priority);
        assert ShapeOwned(shape) && ShapeBucketsValid(shape);
        ShapeHeapOrderedFramed@BeforeChild(shape.right);
        ShapeHeapOrderedFramed@BeforeChild(shape.left);
        ShapeRootInNodes(childShape);
        ShapeHeapPriorityBound(shape.right, node.priority);
        ghost var joined := QueryBranch(node, shape.left, childShape);
        assert ShapeValid(joined.left) && ShapeValid(joined.right);
        assert ShapeOrdered(joined) && ShapeOwned(joined) && ShapeBucketsValid(joined);
        assert ShapeHeapOrdered(joined);
        assert forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n);
        forall n: QueryNode | n in ShapeNodes(shape.left)
          ensures ShapeAccumulatedAdd(shape.left, n.key) ==
            old@BeforeChild(ShapeAccumulatedAdd(shape.left, n.key))
        {
          ShapeAccumulatedAddFramed@BeforeChild(shape.left, n.key);
        }
        label BeforeLink:
        this.LinkMergeChildOwned(node, false, child, joined);
        root := node;
        resultShape := joined;
        assert ShapeNodes(joined) <= ShapeNodes(shape);
        forall n: QueryNode | n in ShapeNodes(shape) && n.key == key
          ensures ((n in ShapeNodes(resultShape)) <==> n.count > 0) &&
            RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)
        {
          assert n in ShapeNodes(shape.right);
          assert (n in ShapeNodes(joined)) <==> (n in ShapeNodes(childShape));
          assert old@BeforeChild(n.items[..n.count]) == old(n.items[..n.count]);
        }
        forall n: QueryNode | n in ShapeNodes(joined)
          ensures ShapeAccumulatedAdd(joined, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
        {
          assert old@BeforeChild(node.add) == 0 && old@BeforeLink(node.add) == 0;
          assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) == old(ShapeAccumulatedAdd(shape, n.key));
          if n in ShapeNodes(childShape) {
            assert node.key < n.key;
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) ==
              old@BeforeChild(node.add) + old@BeforeChild(ShapeAccumulatedAdd(shape.right, n.key));
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) ==
              old@BeforeLink(node.add) + old@BeforeLink(ShapeAccumulatedAdd(childShape, n.key));
            assert old@BeforeLink(ShapeAccumulatedAdd(childShape, n.key)) ==
              old@BeforeChild(ShapeAccumulatedAdd(shape.right, n.key));
          } else if n == node {
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) == old@BeforeChild(node.add) + old@BeforeChild(node.localAdd);
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) == old@BeforeLink(node.add) + old@BeforeLink(node.localAdd);
            assert old@BeforeLink(node.localAdd) == old@BeforeChild(node.localAdd);
          } else {
            assert n in ShapeNodes(shape.left) && n.key < node.key;
            assert old@BeforeLink(ShapeAccumulatedAdd(joined, n.key)) ==
              old@BeforeLink(node.add) + old@BeforeLink(ShapeAccumulatedAdd(shape.left, n.key));
            assert old@BeforeChild(ShapeAccumulatedAdd(shape, n.key)) ==
              old@BeforeChild(node.add) + old@BeforeChild(ShapeAccumulatedAdd(shape.left, n.key));
          }
        }
      }
    }

    method {:isolate_assertions} Remove(key: int, id: int, ghost shape: QueryShape := QueryEmpty)
      requires ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      modifies this, ShapeNodes(shape), ShapeArrays(shape)
      ensures exists resultShape: QueryShape ::
        ShapeRoot(resultShape) == this.root &&
        ShapeNodes(resultShape) <= ShapeNodes(shape) &&
        ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape) &&
        ShapeBucketsValid(resultShape) && ShapeHeapOrdered(resultShape) &&
        (forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0 && allocated(n)) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) ==>
          n.items == old(n.items) && n.priority == old(n.priority)) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) && n.key != key ==>
          n in ShapeNodes(resultShape) && n.count == old(n.count) &&
          n.items[..n.count] == old(n.items[..n.count])) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) && n.key == key ==>
          ((n in ShapeNodes(resultShape)) <==> n.count > 0) &&
          RemovedFrom(old(n.items[..n.count]), n.items[..n.count], id)) &&
        (forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
          ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key)))
    {
      var newRoot, resultShape := this.RemoveAtOwned(this.root, key, id, shape);
      label BeforeRootChange:
      this.root := newRoot;
      ShapeHeapOrderedFramed@BeforeRootChange(resultShape);
      forall n: QueryNode | n in ShapeNodes(resultShape)
        ensures ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforeRootChange(resultShape, n.key);
      }
    }

    method {:isolate_assertions} ApplyHighSubtreeAddOwned(high: QueryNode?, delta: int,
        ghost lowShape: QueryShape, ghost highShape: QueryShape)
      requires ShapeRoot(highShape) == high
      requires ShapeValid(lowShape) && ShapeValid(highShape)
      requires ShapeOrdered(lowShape) && ShapeOrdered(highShape)
      requires ShapeOwned(lowShape) && ShapeOwned(highShape)
      requires ShapeBucketsValid(lowShape) && ShapeBucketsValid(highShape)
      requires ShapeHeapOrdered(lowShape) && ShapeHeapOrdered(highShape)
      requires ShapeNodes(lowShape) * ShapeNodes(highShape) == {}
      requires forall n: QueryNode :: n in ShapeNodes(lowShape) ==> allocated(n)
      requires forall n: QueryNode :: n in ShapeNodes(highShape) ==> allocated(n)
      modifies ShapeNodes(highShape)
      ensures ShapeValid(lowShape) && ShapeValid(highShape)
      ensures ShapeOrdered(lowShape) && ShapeOrdered(highShape)
      ensures ShapeOwned(lowShape) && ShapeOwned(highShape)
      ensures ShapeBucketsValid(lowShape) && ShapeBucketsValid(highShape)
      ensures ShapeHeapOrdered(lowShape) && ShapeHeapOrdered(highShape)
      ensures ShapeArrays(lowShape) == old(ShapeArrays(lowShape))
      ensures ShapeArrays(highShape) == old(ShapeArrays(highShape))
      ensures forall n: QueryNode :: n in ShapeNodes(lowShape) + ShapeNodes(highShape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(lowShape) ==>
        ShapeAccumulatedAdd(lowShape, n.key) == old(ShapeAccumulatedAdd(lowShape, n.key))
      ensures forall n: QueryNode :: n in ShapeNodes(highShape) ==>
        ShapeAccumulatedAdd(highShape, n.key) ==
          old(ShapeAccumulatedAdd(highShape, n.key)) + delta
    {
      if high == null {
        assert highShape.QueryEmpty?;
        return;
      }
      label BeforeApply:
      assert high in ShapeNodes(highShape) && high !in ShapeNodes(lowShape);
      this.ApplySubtreeAddOwned(high, delta, highShape);
      assert unchanged@BeforeApply(ShapeNodes(lowShape));
      ShapeHeapOrderedFramed@BeforeApply(lowShape);
      forall n: QueryNode | n in ShapeNodes(lowShape)
        ensures ShapeAccumulatedAdd(lowShape, n.key) ==
          old(ShapeAccumulatedAdd(lowShape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforeApply(lowShape, n.key);
      }
    }

    method {:isolate_assertions} RangeAddKeysGreaterThanOwned(key: int, delta: int,
        ghost shape: QueryShape) returns (ghost joined: QueryShape)
      requires ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies this, ShapeNodes(shape)
      ensures ShapeRoot(joined) == this.root
      ensures this.scratch == old(this.scratch)
      ensures ShapeValid(joined) && ShapeOrdered(joined) && ShapeOwned(joined)
      ensures ShapeBucketsValid(joined) && ShapeHeapOrdered(joined)
      ensures ShapeNodes(joined) == ShapeNodes(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        ShapeAccumulatedAdd(joined, n.key) ==
          old(ShapeAccumulatedAdd(shape, n.key)) + (if key < n.key then delta else 0)
    {
      ShapeSplitMergePreconditions(shape, key);
      label BeforeSplit:
      var low, high := this.Split(this.root, key, shape);
      ghost var lowShape := ShapeSplitLow(shape, key);
      ghost var highShape := ShapeSplitHigh(shape, key);
      label BeforeApply:
      this.ApplyHighSubtreeAddOwned(high, delta, lowShape, highShape);
      assert ShapeArrays(lowShape) * ShapeArrays(highShape) == {};
      label BeforeMerge:
      var merged, j := this.MergeOwned(low, high, lowShape, highShape);
      joined := j;
      forall n: QueryNode | n in ShapeNodes(shape)
        ensures ShapeAccumulatedAdd(joined, n.key) ==
          old@BeforeSplit(ShapeAccumulatedAdd(shape, n.key)) + (if key < n.key then delta else 0)
      {
        if n in ShapeNodes(lowShape) {
          assert n.key <= key;
        } else {
          assert n in ShapeNodes(highShape) && key < n.key;
        }
      }
      label AfterMerge:
      this.root := merged;
      ShapeHeapOrderedFramed@AfterMerge(joined);
      forall n: QueryNode | n in ShapeNodes(shape)
        ensures ShapeAccumulatedAdd(joined, n.key) ==
          old@BeforeSplit(ShapeAccumulatedAdd(shape, n.key)) + (if key < n.key then delta else 0)
      {
        ShapeAccumulatedAddFramed@AfterMerge(joined, n.key);
      }
    }

    method RangeAddKeysGreaterThan(key: int, delta: int, ghost shape: QueryShape := QueryEmpty)
      requires ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      modifies this, ShapeNodes(shape)
      ensures exists resultShape: QueryShape ::
        ShapeRoot(resultShape) == this.root &&
        ShapeNodes(resultShape) == ShapeNodes(shape) &&
        ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape) &&
        ShapeBucketsValid(resultShape) && ShapeHeapOrdered(resultShape) &&
        (forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0 && allocated(n)) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) ==>
          n.items == old(n.items) && n.count == old(n.count) &&
          n.items[..n.count] == old(n.items[..n.count]) && n.priority == old(n.priority)) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) ==>
          ShapeAccumulatedAdd(resultShape, n.key) ==
            old(ShapeAccumulatedAdd(shape, n.key)) + (if key < n.key then delta else 0))
    {
      ghost var resultShape := this.RangeAddKeysGreaterThanOwned(key, delta, shape);
    }

  }
}
