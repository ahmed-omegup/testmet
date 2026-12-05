include "QueryTreapSplitMerge.dfy"

module FastQueryTreapInsert refines FastQueryTreapSplitMerge {
  class QueriesTreap ... {
    method AddAtLeaf(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int) returns (root: QueryNode)
      requires node.left == null && node.right == null
      requires node.BucketValid() && node.CacheValid()
      requires node.count > 0
      requires node.left != node && node.right != node
      requires key == node.key ||
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies node, node.items
      ensures key == node.key ==>
        root == node && root.BucketValid() && root.CacheValid() &&
        root.count == old(node.count) + 1 &&
        root.items[old(node.count)].id == id &&
        root.items[old(node.count)].baseScore +
          root.localAdd + root.add + accumulated == effective
      ensures key < node.key ==>
        root == node && node.left != null && node.left.key == key &&
        node.left.priority <= node.priority &&
        node.BucketValid() && node.CacheValid()
      ensures key > node.key ==>
        root == node && node.right != null && node.right.key == key &&
        node.right.priority <= node.priority &&
        node.BucketValid() && node.CacheValid()
    {
      if key == node.key {
        this.InsertAtExistingKey(node, id, effective, maxCap, accumulated);
        root := node;
      } else if key < node.key {
        var inserted := this.InsertNewLeftWithoutRotation(
          node, key, id, effective, maxCap, accumulated + node.add);
        root := node;
      } else {
        var inserted := this.InsertNewRightWithoutRotation(
          node, key, id, effective, maxCap, accumulated + node.add);
        root := node;
      }
    }

    method {:isolate_assertions} AddExistingRootKeyOwned(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int, ghost shape: QueryShape)
        returns (target: QueryNode, oldCount: nat, targetAccumulated: int)
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeRoot(shape) == node
      requires ShapeOrdered(shape) && key == node.key
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && n.BucketValid() && allocated(n)
      modifies node, node.items
      ensures ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.BucketValid() && n.count > 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.left == old(n.left) && n.right == old(n.right) &&
        n.add == old(n.add) && n.localAdd == old(n.localAdd) &&
        n.priority == old(n.priority)
      ensures node.BucketValid() && node.CacheValid()
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) || fresh(n.items)
      ensures target == node && target in ShapeNodes(shape) && target.key == key
      ensures target.BucketValid() && old(target.BucketValid())
      ensures oldCount == old(target.count) && target.count == oldCount + 1
      ensures target.items[..oldCount] == old(target.items[..target.count])
      ensures old(target.count) == old(target.items.Length) ==> fresh(target.items)
      ensures old(target.count) < old(target.items.Length) ==> target.items == old(target.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.BucketValid() && old(n.BucketValid()) &&
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures oldCount < target.items.Length
      ensures target.items[oldCount] != null && fresh(target.items[oldCount])
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore +
        target.localAdd + target.add + targetAccumulated == effective
      ensures targetAccumulated + target.localAdd + target.add ==
        accumulated + old(ShapeAccumulatedAdd(shape, key))
    {
      assert shape.QueryBranch? && shape.node == node;
      oldCount := node.count;
      targetAccumulated := accumulated;
      this.InsertAtExistingKey(node, id, effective, maxCap, accumulated);
      target := node;
    }

    method {:isolate_assertions} AddExistingKeyOwned(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int, ghost shape: QueryShape)
        returns (target: QueryNode, oldCount: nat, targetAccumulated: int)
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeRoot(shape) == node
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.BucketValid()
      requires exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key
      requires ShapeOrdered(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies ShapePathNodes(shape, key), ShapePathArrays(shape, key)
      ensures ShapeValid(shape)
      ensures ShapeOwned(shape)
      ensures ShapeOrdered(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.BucketValid()
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.left == old(n.left) && n.right == old(n.right) &&
        n.add == old(n.add) && n.localAdd == old(n.localAdd) &&
        n.priority == old(n.priority)
      ensures node.BucketValid() && node.CacheValid()
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) || fresh(n.items)
      ensures target in ShapeNodes(shape) && target.key == key
      ensures target.BucketValid() && old(target.BucketValid())
      ensures oldCount == old(target.count)
      ensures target.count == oldCount + 1
      ensures target.items[..oldCount] == old(target.items[..target.count])
      ensures old(target.count) == old(target.items.Length) ==> fresh(target.items)
      ensures old(target.count) < old(target.items.Length) ==> target.items == old(target.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.BucketValid() && old(n.BucketValid()) &&
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures oldCount < target.items.Length
      ensures target.items[oldCount] != null && fresh(target.items[oldCount])
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore +
        target.localAdd + target.add + targetAccumulated == effective
      ensures targetAccumulated + target.localAdd + target.add ==
        accumulated + old(ShapeAccumulatedAdd(shape, key))
      decreases shape, 1
    {
      assert shape.QueryBranch?;
      assert shape.node == node;
      if key == node.key {
        target, oldCount, targetAccumulated :=
          this.AddExistingRootKeyOwned(node, key, id, effective, maxCap, accumulated, shape);
      } else {
        target, oldCount, targetAccumulated :=
          this.AddExistingDescendantKeyOwned(node, key, id, effective, maxCap, accumulated, shape);
      }
    }

    method {:isolate_assertions} AddExistingDescendantKeyOwned(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int, accumulated: int, ghost shape: QueryShape)
        returns (target: QueryNode, oldCount: nat, targetAccumulated: int)
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeRoot(shape) == node
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.BucketValid()
      requires exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key
      requires ShapeOrdered(shape) && key != node.key
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      modifies ShapePathNodes(shape, key), ShapePathArrays(shape, key)
      ensures ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.BucketValid() && n.count > 0
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.left == old(n.left) && n.right == old(n.right) &&
        n.add == old(n.add) && n.localAdd == old(n.localAdd) &&
        n.priority == old(n.priority)
      ensures node.BucketValid() && node.CacheValid()
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.items == old(n.items) || fresh(n.items)
      ensures target in ShapeNodes(shape) && target.key == key
      ensures target.BucketValid() && old(target.BucketValid())
      ensures oldCount == old(target.count) && target.count == oldCount + 1
      ensures target.items[..oldCount] == old(target.items[..target.count])
      ensures old(target.count) == old(target.items.Length) ==> fresh(target.items)
      ensures old(target.count) < old(target.items.Length) ==> target.items == old(target.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.BucketValid() && old(n.BucketValid()) &&
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures oldCount < target.items.Length
      ensures target.items[oldCount] != null && fresh(target.items[oldCount])
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore +
        target.localAdd + target.add + targetAccumulated == effective
      ensures targetAccumulated + target.localAdd + target.add ==
        accumulated + old(ShapeAccumulatedAdd(shape, key))
      decreases shape, 0
    {
      ghost var leftShape := shape.left;
      ghost var rightShape := shape.right;
      assert shape.QueryBranch? && shape.node == node;
      if key < node.key {
        ShapePathWithinShape(leftShape, key);
        ShapePathLeftSubset(node, leftShape, rightShape, key);
        assert shape == QueryBranch(node, leftShape, rightShape);
        assert ShapePathNodes(leftShape, key) <= ShapePathNodes(shape, key);
        assert ShapePathArrays(leftShape, key) <= ShapePathArrays(shape, key);
        assert ShapeNodes(leftShape) * ShapeNodes(rightShape) == {};
        assert ShapeArrays(leftShape) * ShapeArrays(rightShape) == {};
        assert node !in ShapePathNodes(leftShape, key);
        target, oldCount, targetAccumulated := this.AddExistingKeyOwned(node.left, key, id, effective, maxCap,
          accumulated + node.add, leftShape);
        assert target.key == key && key < node.key;
        assert target != node;
        this.Pull(node);
      } else {
        ShapePathWithinShape(rightShape, key);
        ShapePathRightSubset(node, leftShape, rightShape, key);
        assert shape == QueryBranch(node, leftShape, rightShape);
        assert ShapePathNodes(rightShape, key) <= ShapePathNodes(shape, key);
        assert ShapePathArrays(rightShape, key) <= ShapePathArrays(shape, key);
        assert ShapeNodes(leftShape) * ShapeNodes(rightShape) == {};
        assert ShapeArrays(leftShape) * ShapeArrays(rightShape) == {};
        assert node !in ShapePathNodes(rightShape, key);
        target, oldCount, targetAccumulated := this.AddExistingKeyOwned(node.right, key, id, effective, maxCap,
          accumulated + node.add, rightShape);
        assert target.key == key && key > node.key;
        assert target != node;
        this.Pull(node);
      }
    }

    method AddExistingKey(key: int, id: int, effective: int, maxCap: int,
        ghost shape: QueryShape)
        returns (target: QueryNode, oldCount: nat, targetAccumulated: int)
      requires this.root != null && ShapeRoot(shape) == this.root
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
      requires exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key
      modifies ShapePathNodes(shape, key), ShapePathArrays(shape, key)
      ensures this.root == old(this.root)
      ensures ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      ensures ShapeBucketsValid(shape)
      ensures target in ShapeNodes(shape) && target.key == key
      ensures target.count == oldCount + 1
      ensures oldCount == old(target.count)
      ensures target.items[..oldCount] == old(target.items[..target.count])
      ensures old(target.count) == old(target.items.Length) ==> fresh(target.items)
      ensures old(target.count) < old(target.items.Length) ==> target.items == old(target.items)
      ensures forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
        n.items == old(n.items) && n.count == old(n.count) &&
        n.items[..n.count] == old(n.items[..n.count])
      ensures forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.add == old(n.add) && n.localAdd == old(n.localAdd)
      ensures target.items[oldCount] != null && fresh(target.items[oldCount])
      ensures target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore + target.localAdd +
        target.add + targetAccumulated == effective
    {
      target, oldCount, targetAccumulated := this.AddExistingKeyOwned(
        this.root, key, id, effective, maxCap, 0, shape);
    }

    method AddNewLeftLeafOwned(node: QueryNode, key: int,
        id: int, effective: int, maxCap: int, accumulated: int,
        ghost shape: QueryShape)
        returns (inserted: QueryNode, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape)
      requires ShapeValid(shape.right)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      requires node.BucketValid() && node.CacheValid() && node.count > 0
      requires node.left == null && node.right != node
      requires forall n: QueryNode :: n in ShapeNodes(shape.right) ==> allocated(n)
      requires key < node.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies node
      ensures inserted.key == key && inserted.count == 1
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.add == 0 && inserted.localAdd == 0
      ensures fresh(inserted)
      ensures inserted != node
      ensures inserted.left == null && inserted.right == null
      ensures inserted.items.Length > 0
      ensures inserted.items[0] != null && inserted.items[0].id == id
      ensures inserted.items[0].maxCap == maxCap
      ensures inserted.items[0].baseScore + accumulated + node.add == effective
      ensures ShapeRoot(resultShape) == node
      ensures resultShape == QueryBranch(node,
        QueryBranch(inserted, QueryEmpty, QueryEmpty), shape.right)
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {inserted}
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      ensures node.left == inserted && node.right == old(node.right)
      ensures node.priority == old(node.priority)
      ensures node.BucketValid() && node.CacheValid()
      ensures node.add == old(node.add)
      ensures inserted.BucketValid() && inserted.CacheValid()
    {
      ShapeRootNullIsEmpty(shape.left);
      assert shape.QueryBranch?;
      assert shape.node == node;
      assert shape.left.QueryEmpty?;
      inserted := this.InsertNewLeftWithoutRotation(
        node, key, id, effective, maxCap, accumulated + node.add);
      assert inserted != node;
      resultShape := QueryBranch(node,
        QueryBranch(inserted, QueryEmpty, QueryEmpty), shape.right);
    }

    method AddNewRightLeafOwned(node: QueryNode, key: int,
        id: int, effective: int, maxCap: int, accumulated: int,
        ghost shape: QueryShape)
        returns (inserted: QueryNode, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape)
      requires ShapeValid(shape.left)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      requires node.BucketValid() && node.CacheValid() && node.count > 0
      requires node.right == null && node.left != node
      requires forall n: QueryNode :: n in ShapeNodes(shape.left) ==> allocated(n)
      requires key > node.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies node
      ensures inserted.key == key && inserted.count == 1
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.add == 0 && inserted.localAdd == 0
      ensures fresh(inserted)
      ensures inserted != node
      ensures inserted.left == null && inserted.right == null
      ensures inserted.items.Length > 0
      ensures inserted.items[0] != null && inserted.items[0].id == id
      ensures inserted.items[0].maxCap == maxCap
      ensures inserted.items[0].baseScore + accumulated + node.add == effective
      ensures ShapeRoot(resultShape) == node
      ensures resultShape == QueryBranch(node, shape.left,
        QueryBranch(inserted, QueryEmpty, QueryEmpty))
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {inserted}
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      ensures node.right == inserted && node.left == old(node.left)
      ensures node.priority == old(node.priority)
      ensures node.BucketValid() && node.CacheValid()
      ensures node.add == old(node.add)
      ensures inserted.BucketValid() && inserted.CacheValid()
    {
      ShapeRootNullIsEmpty(shape.right);
      assert shape.QueryBranch?;
      assert shape.node == node;
      assert shape.right.QueryEmpty?;
      inserted := this.InsertNewRightWithoutRotation(
        node, key, id, effective, maxCap, accumulated + node.add);
      assert inserted != node;
      resultShape := QueryBranch(node,
        shape.left, QueryBranch(inserted, QueryEmpty, QueryEmpty));
    }

    method AddNewKeyRightLeftOwned(node: QueryNode,
        key: int, id: int, effective: int, maxCap: int,
        ghost shape: QueryShape)
        returns (inserted: QueryNode, ghost resultShape: QueryShape,
          ghost pathOffset: int)
      requires ShapeRoot(shape) == node && ShapeValid(shape) && ShapeOrdered(shape)
      requires node.right != null && node.right != node
      requires node.right.left == null
      requires node.BucketValid() && node.CacheValid()
      requires node.right.BucketValid() && node.right.CacheValid()
      requires node.right.count > 0
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      requires ShapeValid(shape.right)
      requires forall n: QueryNode :: n in ShapeNodes(shape.right.right) ==> allocated(n)
      requires key < node.right.key && node.key < node.right.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.right.priority
      modifies node, node.right
      ensures ShapeRoot(resultShape) == node
      ensures resultShape == QueryBranch(node, shape.left,
        QueryBranch(old(node.right), QueryBranch(inserted, QueryEmpty, QueryEmpty),
          shape.right.right))
      ensures node.right != null && node.right == old(node.right) &&
        node.right.add == old(node.right.add)
      ensures node.right.left == inserted
      ensures inserted.key == key && inserted.count == 1
      ensures inserted.CacheValid() && inserted.BucketValid()
      ensures inserted.items[0] != null && inserted.items[0].id == id
      ensures inserted.items[0].maxCap == maxCap
      ensures pathOffset == node.add + node.right.add
      ensures inserted.items[0].baseScore + pathOffset == effective
      ensures node.BucketValid() && node.CacheValid()
      ensures node.right.BucketValid() && node.right.CacheValid()
    {
      assert shape.QueryBranch?;
      assert shape.node == node;
      assert shape.right.QueryBranch?;
      assert shape.right.node == node.right;
      ShapeRootNullIsEmpty(shape.right.left);
      var child := node.right;
      assert child != null;
      var rightShape := shape.right;
      pathOffset := node.add + child.add;
      inserted, rightShape := this.AddNewLeftLeafOwned(
        child, key, id, effective, maxCap, node.add, rightShape);
      assert pathOffset == node.add + child.add;
      assert inserted.items[0].baseScore + node.add + child.add == effective;
      assert inserted != child;
      assert inserted.CacheValid() && inserted.BucketValid();
      assert inserted != node;
      assert inserted.left == null && inserted.right == null;
      this.Pull(node);
      assert inserted.CacheValid() && inserted.BucketValid();
      assert node.add == old(node.add);
      assert child.add == old(child.add);
      resultShape := QueryBranch(node, shape.left, rightShape);
    }

    method AddNewKeyNoRotationOwned(node: QueryNode?,
        key: int, id: int, effective: int, maxCap: int, accumulated: int,
        ghost shape: QueryShape)
        returns (resultRoot: QueryNode, inserted: QueryNode,
          ghost resultShape: QueryShape, ghost scoreOffset: int)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOrdered(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && allocated(n)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.key != key
      requires forall n: QueryNode :: n in ShapePathNodes(shape, key) ==>
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= n.priority
      modifies ShapePathNodes(shape, key)
      ensures ShapeRoot(resultShape) == resultRoot
      ensures resultShape == ShapeInsertAt(shape, key, inserted)
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {inserted}
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape)
      ensures forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
        n.count > 0 && n.BucketValid() && allocated(n)
      ensures fresh(inserted)
      ensures inserted.CacheValid()
      ensures inserted.add == 0 && inserted.localAdd == 0
      ensures inserted.key == key && inserted.count == 1
      ensures inserted.left == null && inserted.right == null
      ensures inserted.items.Length > 0 && inserted.items[0] != null
      ensures inserted.items[0].id == id && inserted.items[0].maxCap == maxCap
      ensures inserted.items[0].baseScore + scoreOffset == effective
      ensures scoreOffset == accumulated + old(ShapeAccumulatedAdd(shape, key))
      ensures node != null ==> resultRoot == node
      ensures node == null ==> resultRoot == inserted
      ensures node != null ==> node.priority == old(node.priority)
      decreases shape
    {
      if node == null {
        ShapeRootNullIsEmpty(shape);
        inserted := new QueryNode(key, id, effective - accumulated, maxCap);
        resultRoot := inserted;
        resultShape := QueryBranch(inserted, QueryEmpty, QueryEmpty);
        scoreOffset := accumulated;
        assert ShapeNodes(resultShape) == {inserted};
        assert ShapeValid(resultShape);
        assert ShapeOrdered(resultShape);
      } else {
        assert shape.QueryBranch?;
        assert shape.node == node;
        if key == node.key {
          assert false;
        } else if key < node.key {
          assert node.key != key;
          ghost var childShape := shape.left;
          if node.left == null {
            ShapeRootNullIsEmpty(childShape);
            assert node.left == null;
            assert node in ShapePathNodes(shape, key);
            var leaf, updated := this.AddNewLeftLeafOwned(
              node, key, id, effective, maxCap, accumulated, shape);
            inserted := leaf;
            resultRoot := node;
            scoreOffset := accumulated + node.add;
            resultShape := updated;
          } else {
            assert childShape.QueryBranch?;
            var childNode := node.left;
            assert ShapeRoot(childShape) == childNode;
            ghost var childNodes := ShapeNodes(childShape);
            ghost var siblingNodes := ShapeNodes(shape.right);
            assert node !in childNodes;
            assert node !in siblingNodes;
            assert childNodes * siblingNodes == {};
            ShapePathWithinShape(childShape, key);
            assert ShapePathNodes(childShape, key) <= childNodes;
            ShapePathLeftSubset(node, childShape, shape.right, key);
            assert ShapePathNodes(childShape, key) <= ShapePathNodes(shape, key);
            assert node !in ShapePathNodes(childShape, key);
            assert node.left != node && node.right != node;
            var childRoot, childInserted, updatedChild, childOffset :=
              this.AddNewKeyNoRotationOwned(
              childNode, key, id, effective, maxCap, accumulated + node.add,
              childShape);
            assert childRoot == childNode;
            assert node.left == childNode;
            assert childInserted != node;
            assert childInserted.CacheValid();
            assert ShapeNodes(updatedChild) == childNodes + {childInserted};
            assert childInserted !in siblingNodes;
            this.Pull(node);
            assert childInserted.CacheValid();
            resultRoot := node;
            inserted := childInserted;
            scoreOffset := childOffset;
            resultShape := QueryBranch(node, updatedChild, shape.right);
          }
        } else {
          assert node.key != key;
          ghost var childShape := shape.right;
          if node.right == null {
            ShapeRootNullIsEmpty(childShape);
            assert node.right == null;
            assert node in ShapePathNodes(shape, key);
            var leaf, updated := this.AddNewRightLeafOwned(
              node, key, id, effective, maxCap, accumulated, shape);
            inserted := leaf;
            resultRoot := node;
            scoreOffset := accumulated + node.add;
            resultShape := updated;
          } else {
            assert childShape.QueryBranch?;
            var childNode := node.right;
            assert ShapeRoot(childShape) == childNode;
            ghost var siblingNodes := ShapeNodes(shape.left);
            ghost var childNodes := ShapeNodes(childShape);
            assert node !in childNodes;
            assert node !in siblingNodes;
            assert siblingNodes * childNodes == {};
            ShapePathWithinShape(childShape, key);
            assert ShapePathNodes(childShape, key) <= childNodes;
            ShapePathRightSubset(node, shape.left, childShape, key);
            assert ShapePathNodes(childShape, key) <= ShapePathNodes(shape, key);
            assert node !in ShapePathNodes(childShape, key);
            assert node.left != node && node.right != node;
            var childRoot, childInserted, updatedChild, childOffset :=
              this.AddNewKeyNoRotationOwned(
              childNode, key, id, effective, maxCap, accumulated + node.add,
              childShape);
            assert childRoot == childNode;
            assert node.right == childNode;
            assert childInserted != node;
            assert childInserted.CacheValid();
            assert ShapeNodes(updatedChild) == childNodes + {childInserted};
            assert childInserted !in siblingNodes;
            this.Pull(node);
            assert childInserted.CacheValid();
            resultRoot := node;
            inserted := childInserted;
            scoreOffset := childOffset;
            resultShape := QueryBranch(node, shape.left, updatedChild);
          }
        }
      }
    }

    method FindNodeByKey(node: QueryNode?, key: int, ghost shape: QueryShape)
        returns (target: QueryNode?)
      requires ShapeRoot(shape) == node && ShapeLinked(shape)
      requires ShapeOrdered(shape)
      ensures target != null ==> target in ShapeNodes(shape) && target.key == key
      ensures target == null ==> forall n: QueryNode :: n in ShapeNodes(shape) ==> n.key != key
      ensures (exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key) ==>
        target != null
      decreases shape
    {
      if node == null {
        assert shape.QueryEmpty?;
        target := null;
      } else {
        assert shape.QueryBranch?;
        assert shape.node == node;
        if key == node.key {
          target := node;
        } else if key < node.key {
          target := this.FindNodeByKey(node.left, key, shape.left);
        } else {
          target := this.FindNodeByKey(node.right, key, shape.right);
        }
      }
    }

  }
}
