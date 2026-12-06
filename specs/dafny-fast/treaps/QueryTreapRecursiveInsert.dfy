include "QueryTreapCore.dfy"

module FastQueryTreapRecursiveInsert refines FastQueryTreapCore {
  class QueriesTreap ... {
    method {:isolate_assertions} AddAtRecursiveOwned(node: QueryNode?, key: int, id: int,
        effective: int, maxCap: int, accumulated: int, ghost shape: QueryShape)
        returns (root: QueryNode, target: QueryNode, ghost oldCount: nat,
          ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      modifies ShapeNodes(shape), ShapeArrays(shape)
      ensures ShapeRoot(resultShape) == root
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape)
      ensures ShapeBucketsValid(resultShape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0
      ensures old(ShapeHeapOrdered(shape)) ==>
        ShapeHeapOrdered(resultShape) && (node == null || root == node || root == target)
      ensures root.add == 0
      ensures target in ShapeNodes(resultShape) && target.key == key
      ensures target.count == oldCount + 1
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore + accumulated +
        ShapeAccumulatedAdd(resultShape, key) == effective
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {target}
      ensures target !in ShapeNodes(shape) ==> fresh(target) && oldCount == 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        n.items in old(ShapeArrays(shape)) || fresh(n.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures target in ShapeNodes(shape) ==>
        oldCount == old(target.count) &&
        target.items[..oldCount] == old(target.items[..target.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      decreases shape
    {
      if node == null {
        root := new QueryNode(key, id, effective - accumulated, maxCap);
        target := root;
        oldCount := 0;
        resultShape := QueryBranch(root, QueryEmpty, QueryEmpty);
        assert target.items[oldCount].baseScore + accumulated +
          ShapeAccumulatedAdd(resultShape, key) == effective;
      } else {
        assert shape.QueryBranch? && shape.node == node;
        this.PushOwned(node, shape);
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
        label AfterPush:
        if key == node.key {
          oldCount := node.count;
          this.InsertAtExistingKey(node, id, effective, maxCap, accumulated);
          root := node;
          target := node;
          resultShape := shape;
          if old(ShapeHeapOrdered(shape)) {
            assert old@AfterPush(ShapeHeapOrdered(shape));
            assert forall n: QueryNode :: n in ShapeNodes(shape) ==>
              n.priority == old@AfterPush(n.priority);
            ShapeHeapOrderedFramed@AfterPush(shape);
          }
          assert target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(resultShape, key) == effective;
          forall n: QueryNode | n in ShapeNodes(shape) && n != target
            ensures n.items == old(n.items) && n.count == old(n.count) &&
              n.items[..n.count] == old(n.items[..n.count])
          {
            assert n.items != old(node.items);
          }
          forall n: QueryNode | n in ShapeNodes(shape)
            ensures ShapeAccumulatedAdd(shape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeAccumulatedAddFramed@AfterPush(shape, n.key);
          }
        } else if key < node.key {
          var child, inserted, count, childShape :=
            this.AddAtRecursiveOwned(node.left, key, id, effective, maxCap,
              accumulated, shape.left);
          if old(ShapeHeapOrdered(shape)) {
            assert old@AfterPush(ShapeHeapOrdered(shape));
            assert ShapeHeapOrdered(childShape);
            assert child == old@AfterPush(node.left) || child == inserted;
            assert child.priority > node.priority ==> child == inserted;
            ShapeHeapGraftReady@AfterPush(shape, childShape, inserted, true);
          }
          assert node !in ShapeNodes(childShape);
          ghost var childOffset := ShapeAccumulatedAdd(childShape, key);
          assert inserted.items[count].baseScore + accumulated + childOffset == effective;
          ghost var joined := QueryBranch(node, childShape, shape.right);
          assert node.add == old@AfterPush(node.add) &&
            node.localAdd == old@AfterPush(node.localAdd);
          assert forall n: QueryNode :: n in ShapeNodes(shape.left) ==>
            ShapeAccumulatedAdd(childShape, n.key) ==
              old@AfterPush(ShapeAccumulatedAdd(shape.left, n.key));
          assert forall n: QueryNode :: n in ShapeNodes(shape.right) ==>
            n.add == old@AfterPush(n.add) && n.localAdd == old@AfterPush(n.localAdd);
          forall n: QueryNode | n in ShapeNodes(shape)
            ensures ShapeAccumulatedAdd(joined, n.key) ==
              old(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeGraftPreservesExistingAdd@AfterPush(shape, childShape, true, n.key);
          }
          target := inserted;
          oldCount := count;
          assert node.add == 0 && child.add == 0;
          assert ShapeAccumulatedAdd(joined, key) == childOffset;
          assert target in ShapeNodes(childShape);
          assert target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(joined, key) == effective;
          assert ShapeValid(joined.left) && ShapeValid(joined.right);
          assert ShapeOrdered(joined);
          assert ShapeOwned(joined);
          forall n: QueryNode | n in ShapeNodes(joined)
            ensures n.BucketValid()
          {
            if n in ShapeNodes(childShape) {
              assert ShapeBucketsValid(childShape);
            } else if n == node {
              assert node.BucketValid();
            } else {
              assert n in ShapeNodes(shape.right);
              assert n.BucketValid();
            }
          }
          forall n: QueryNode | n in ShapeNodes(shape) && n != target
            ensures n.items == old(n.items) && n.count == old(n.count) &&
              n.items[..n.count] == old(n.items[..n.count])
          {
            if n in ShapeNodes(shape.left) {
              assert n.items == old(n.items) && n.count == old(n.count);
            } else {
              assert n !in ShapeNodes(shape.left);
              assert n.items !in old(ShapeArrays(shape.left));
            }
          }
          forall n: QueryNode | n in ShapeNodes(joined)
            ensures n.count > 0
            ensures n.items in old(ShapeArrays(shape)) || fresh(n.items)
          {
            if n in ShapeNodes(childShape) {
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape.left)) || fresh(n.items);
              assert old(ShapeArrays(shape.left)) <= old(ShapeArrays(shape));
            } else if n == node {
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape));
            } else {
              assert n in ShapeNodes(shape.right);
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape));
            }
          }
          forall n: QueryNode | n in ShapeNodes(shape) && n != target
            ensures n.items == old(n.items) && n.count == old(n.count) &&
              n.items[..n.count] == old(n.items[..n.count])
          {
            if n in ShapeNodes(shape.right) {
              assert n.items == old(n.items) && n.count == old(n.count);
            } else {
              assert n !in ShapeNodes(shape.right);
              assert n.items !in old(ShapeArrays(shape.right));
            }
          }
          assert forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n);
          label PreLink:
          root, resultShape := this.LinkChildAndRebalanceOwned(node, true, child, joined);
          if old(ShapeHeapOrdered(shape)) {
            assert ShapeHeapOrdered(resultShape);
            assert root == node || root == child;
            assert child.priority > node.priority ==> child == inserted;
            assert root == node || root == inserted;
          }
          assert ShapeAccumulatedAdd(resultShape, key) == old@PreLink(ShapeAccumulatedAdd(joined, key));
          assert target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(resultShape, key) == effective;
        } else {
          var child, inserted, count, childShape :=
            this.AddAtRecursiveOwned(node.right, key, id, effective, maxCap,
              accumulated, shape.right);
          if old(ShapeHeapOrdered(shape)) {
            assert old@AfterPush(ShapeHeapOrdered(shape));
            assert ShapeHeapOrdered(childShape);
            assert child == old@AfterPush(node.right) || child == inserted;
            assert child.priority > node.priority ==> child == inserted;
            ShapeHeapGraftReady@AfterPush(shape, childShape, inserted, false);
          }
          assert node !in ShapeNodes(childShape);
          ghost var childOffset := ShapeAccumulatedAdd(childShape, key);
          assert inserted.items[count].baseScore + accumulated + childOffset == effective;
          ghost var joined := QueryBranch(node, shape.left, childShape);
          assert node.add == old@AfterPush(node.add) &&
            node.localAdd == old@AfterPush(node.localAdd);
          assert forall n: QueryNode :: n in ShapeNodes(shape.right) ==>
            ShapeAccumulatedAdd(childShape, n.key) ==
              old@AfterPush(ShapeAccumulatedAdd(shape.right, n.key));
          assert forall n: QueryNode :: n in ShapeNodes(shape.left) ==>
            n.add == old@AfterPush(n.add) && n.localAdd == old@AfterPush(n.localAdd);
          forall n: QueryNode | n in ShapeNodes(shape)
            ensures ShapeAccumulatedAdd(joined, n.key) ==
              old(ShapeAccumulatedAdd(shape, n.key))
          {
            ShapeGraftPreservesExistingAdd@AfterPush(shape, childShape, false, n.key);
          }
          target := inserted;
          oldCount := count;
          assert node.add == 0 && child.add == 0;
          assert ShapeAccumulatedAdd(joined, key) == childOffset;
          assert target in ShapeNodes(childShape);
          assert target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(joined, key) == effective;
          assert ShapeValid(joined.left) && ShapeValid(joined.right);
          assert ShapeOrdered(joined);
          assert ShapeOwned(joined);
          forall n: QueryNode | n in ShapeNodes(joined)
            ensures n.BucketValid()
          {
            if n in ShapeNodes(childShape) {
              assert ShapeBucketsValid(childShape);
            } else if n == node {
              assert node.BucketValid();
            } else {
              assert n in ShapeNodes(shape.left);
              assert n.BucketValid();
            }
          }
          forall n: QueryNode | n in ShapeNodes(joined)
            ensures n.count > 0
            ensures n.items in old(ShapeArrays(shape)) || fresh(n.items)
          {
            if n in ShapeNodes(childShape) {
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape.right)) || fresh(n.items);
              assert old(ShapeArrays(shape.right)) <= old(ShapeArrays(shape));
            } else if n == node {
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape));
            } else {
              assert n in ShapeNodes(shape.left);
              assert n.count > 0;
              assert n.items in old(ShapeArrays(shape));
            }
          }
          assert forall n: QueryNode :: n in ShapeNodes(joined) ==> allocated(n);
          label PreLink:
          root, resultShape := this.LinkChildAndRebalanceOwned(node, false, child, joined);
          if old(ShapeHeapOrdered(shape)) {
            assert ShapeHeapOrdered(resultShape);
            assert root == node || root == child;
            assert child.priority > node.priority ==> child == inserted;
            assert root == node || root == inserted;
          }
          assert ShapeAccumulatedAdd(resultShape, key) == old@PreLink(ShapeAccumulatedAdd(joined, key));
          assert target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(resultShape, key) == effective;
        }
      }
    }

    method AddOwned(key: int, id: int, effective: int, maxCap: int, ghost shape: QueryShape)
        returns (target: QueryNode, ghost oldCount: nat, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
      modifies this, ShapeNodes(shape), ShapeArrays(shape)
      ensures ShapeRoot(resultShape) == this.root
      ensures this.scratch == old(this.scratch)
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape)
      ensures ShapeBucketsValid(resultShape)
      ensures old(ShapeHeapOrdered(shape)) ==> ShapeHeapOrdered(resultShape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0
      ensures this.root != null && this.root.add == 0
      ensures target in ShapeNodes(resultShape) && target.key == key
      ensures target.count == oldCount + 1
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore +
        ShapeAccumulatedAdd(resultShape, key) == effective
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {target}
      ensures target !in ShapeNodes(shape) ==> fresh(target) && oldCount == 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        n.items in old(ShapeArrays(shape)) || fresh(n.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures target in ShapeNodes(shape) ==>
        oldCount == old(target.count) &&
        target.items[..oldCount] == old(target.items[..target.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
    {
      var newRoot, inserted, count, newShape :=
        this.AddAtRecursiveOwned(this.root, key, id, effective, maxCap, 0, shape);
      label BeforeRootChange:
      this.root := newRoot;
      if old(ShapeHeapOrdered(shape)) {
        assert unchanged@BeforeRootChange(ShapeNodes(newShape));
        ShapeHeapOrderedFramed@BeforeRootChange(newShape);
      }
      ShapeAccumulatedAddFramed@BeforeRootChange(newShape, key);
      forall n: QueryNode | n in ShapeNodes(shape)
        ensures ShapeAccumulatedAdd(newShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key))
      {
        ShapeAccumulatedAddFramed@BeforeRootChange(newShape, n.key);
      }
      target := inserted;
      oldCount := count;
      resultShape := newShape;
    }

  }
}
