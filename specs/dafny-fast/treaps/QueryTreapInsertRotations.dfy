include "QueryTreapInsert.dfy"

module FastQueryTreapInsertRotations refines FastQueryTreapInsert {
  class QueriesTreap ... {
    method AddAtChildLeafRotationOwned(node: QueryNode, child: QueryNode,
        key: int, id: int, effective: int, maxCap: int, accumulated: int,
        isRight: bool, ghost shape: QueryShape)
        returns (result: QueryNode, inserted: QueryNode,
          ghost targetAccumulated: int, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires shape.QueryBranch? && shape.node == node
      requires isRight ==>
        shape.right == QueryBranch(child, QueryEmpty, QueryEmpty) &&
        node.right == child && node.key < child.key && child.key < key
      requires !isRight ==>
        shape.left == QueryBranch(child, QueryEmpty, QueryEmpty) &&
        node.left == child && key < child.key && child.key < node.key
      requires child.left == null && child.right == null
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && allocated(n)
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 > child.priority
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority
      modifies ShapeNodes(shape), ShapeArrays(shape)
      ensures result == node && ShapeRoot(resultShape) == result
      ensures inserted.key == key && inserted.priority > child.priority
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.count == 1
      ensures child.priority == old(child.priority)
      ensures child.left == null && child.right == null
      ensures child.BucketValid() && child.CacheValid()
      ensures isRight ==>
        inserted.left == child && inserted.right == null && node.right == inserted &&
        resultShape == QueryBranch(node, shape.left,
          QueryBranch(inserted, QueryBranch(child, QueryEmpty, QueryEmpty), QueryEmpty))
      ensures !isRight ==>
        inserted.left == null && inserted.right == child && node.left == inserted &&
        resultShape == QueryBranch(node,
          QueryBranch(inserted, QueryEmpty, QueryBranch(child, QueryEmpty, QueryEmpty)),
          shape.right)
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {inserted}
      ensures inserted !in ShapeNodes(shape) && fresh(inserted)
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) &&
        ShapeBucketsValid(resultShape)
      ensures inserted.BucketValid() && inserted.CacheValid()
      ensures inserted.items[0] != null && inserted.items[0].id == id &&
        inserted.items[0].maxCap == maxCap
      ensures inserted.items[0].baseScore + inserted.localAdd +
        inserted.add + targetAccumulated == effective
      ensures targetAccumulated == accumulated + old(node.add)
      ensures node.priority == old(node.priority)
    {
      var rotatedRoot := this.AddAtLeafWithRotation(
        child, key, id, effective - accumulated - node.add, maxCap);
      if isRight {
        node.right := rotatedRoot;
      } else {
        node.left := rotatedRoot;
      }
      this.Pull(node);
      result := node;
      inserted := rotatedRoot;
      targetAccumulated := accumulated + node.add;
      if isRight {
        resultShape := QueryBranch(node, shape.left,
          QueryBranch(rotatedRoot, QueryBranch(child, QueryEmpty, QueryEmpty),
            QueryEmpty));
      } else {
        resultShape := QueryBranch(node,
          QueryBranch(rotatedRoot, QueryEmpty,
            QueryBranch(child, QueryEmpty, QueryEmpty)), shape.right);
      }
      assert ShapeValid(resultShape);
      assert ShapeOrdered(resultShape);
    }

    method AddAtRightRightLeafRotationOwned(
        root: QueryNode, middle: QueryNode, leaf: QueryNode, key: int,
        id: int, effective: int, maxCap: int, accumulated: int,
        ghost shape: QueryShape)
        returns (result: QueryNode, inserted: QueryNode,
          ghost targetAccumulated: int, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == root
      requires shape.QueryBranch? && shape.node == root
      requires shape.right.QueryBranch? && shape.right.node == middle
      requires shape.right.right == QueryBranch(leaf, QueryEmpty, QueryEmpty)
      requires root.right == middle && middle.right == leaf
      requires root.key < middle.key && middle.key < leaf.key && leaf.key < key
      requires leaf.left == null && leaf.right == null
      requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
      requires ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && allocated(n)
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 > leaf.priority
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= middle.priority
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
      modifies ShapeNodes(shape), ShapeArrays(shape)
      ensures result == root && ShapeRoot(resultShape) == result
      ensures inserted.key == key && inserted.count == 1
      ensures inserted.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures inserted.left == leaf && inserted.right == null
      ensures root.right == middle && middle.right == inserted
      ensures resultShape == QueryBranch(root, shape.left,
        QueryBranch(middle, shape.right.left,
          QueryBranch(inserted, QueryBranch(leaf, QueryEmpty, QueryEmpty), QueryEmpty)))
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) + {inserted}
      ensures inserted !in ShapeNodes(shape) && fresh(inserted)
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) &&
        ShapeBucketsValid(resultShape)
      ensures inserted.BucketValid() && inserted.CacheValid()
      ensures leaf.BucketValid() && leaf.CacheValid() &&
        leaf.priority == old(leaf.priority)
      ensures middle.priority == old(middle.priority) &&
        root.priority == old(root.priority)
      ensures inserted.items[0] != null && inserted.items[0].id == id &&
        inserted.items[0].maxCap == maxCap
      ensures inserted.items[0].baseScore + inserted.localAdd +
        inserted.add + targetAccumulated == effective
      ensures targetAccumulated == accumulated + old(root.add) + old(middle.add)
    {
      var middleRoot, newNode, scoreOffset, updatedMiddle :=
        this.AddAtChildLeafRotationOwned(middle, leaf, key, id, effective,
          maxCap, accumulated + root.add, true, shape.right);
      assert middleRoot == middle;
      this.Pull(root);
      result := root;
      inserted := newNode;
      targetAccumulated := scoreOffset;
      resultShape := QueryBranch(root, shape.left, updatedMiddle);
    }

    method AddAtOwned(node: QueryNode?, key: int, id: int,
        effective: int, maxCap: int, accumulated: int,
        ghost shape: QueryShape)
        returns (result: QueryNode, target: QueryNode, oldCount: nat,
          ghost targetAccumulated: int, ghost resultShape: QueryShape)
      requires ShapeRoot(shape) == node
      requires ShapeValid(shape) && ShapeOwned(shape)
      requires ShapeOrdered(shape) && ShapeBucketsValid(shape)
      requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
        n.count > 0 && allocated(n)
      requires (exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key) ||
        ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647) ||
        (node != null && node.left == null && node.right == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > node.priority) ||
        (node != null && node.right != null &&
          node.right.left == null && node.right.right == null &&
          key > node.right.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > node.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority) ||
        (node != null && node.left != null &&
          node.left.left == null && node.left.right == null &&
          key < node.left.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > node.left.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority) ||
        (node != null && node.right != null && node.right.right != null &&
          node.right.right.left == null && node.right.right.right == null &&
          key > node.right.right.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 >
            node.right.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority)
      modifies ShapeNodes(shape), ShapeArrays(shape)
      ensures ShapeRoot(resultShape) == result
      ensures ShapeValid(resultShape) && ShapeOrdered(resultShape) &&
        ShapeBucketsValid(resultShape)
      ensures target in ShapeNodes(resultShape) && target.key == key
      ensures target.BucketValid()
      ensures target.count == oldCount + 1
      ensures target.items[oldCount] != null &&
        target.items[oldCount].id == id &&
        target.items[oldCount].maxCap == maxCap
      ensures target.items[oldCount].baseScore + target.localAdd +
        target.add + targetAccumulated == effective
      ensures ShapeNodes(resultShape) == ShapeNodes(shape) ||
        ShapeNodes(resultShape) == ShapeNodes(shape) + {target}
      ensures target in ShapeNodes(shape) ==> resultShape == shape && result == node
      ensures target !in ShapeNodes(shape) ==>
        ShapeNodes(resultShape) == ShapeNodes(shape) + {target} &&
        oldCount == 0 && fresh(target)
      ensures (target !in ShapeNodes(shape) &&
        old(ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647))) ==>
        resultShape == ShapeInsertAt(shape, key, target)
      ensures (node != null && target !in ShapeNodes(shape) &&
        old(ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647))) ==>
        result == node
      ensures (node != null && (old(node.left) != null || old(node.right) != null) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) ==> n.key != key) &&
        old(ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647))) ==>
        result == node
      ensures (node != null && (old(node.left) != null || old(node.right) != null) &&
        (forall n: QueryNode :: n in ShapeNodes(shape) ==> n.key != key) &&
        old(ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647))) ==>
        resultShape == ShapeInsertAt(shape, key, target)
      ensures (node != null && old(node.left) == null && old(node.right) == null &&
        target !in ShapeNodes(shape) &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 > old(node.priority)) ==>
        result == target &&
        target.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures (node != null && shape.QueryBranch? && shape.right.QueryBranch? &&
        shape.right.left.QueryEmpty? && shape.right.right.QueryEmpty? &&
        key > shape.right.node.key &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 >
          old(shape.right.node.priority) &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)) ==>
        result == node && oldCount == 0 &&
        target.key == key && target.left == shape.right.node &&
        target.right == null && node.right == target &&
        target.priority > old(shape.right.node.priority) &&
        shape.right.node.left == null && shape.right.node.right == null &&
        shape.right.node.BucketValid() && shape.right.node.CacheValid() &&
        shape.right.node.priority == old(shape.right.node.priority) &&
        resultShape == QueryBranch(node, shape.left,
          QueryBranch(target, QueryBranch(shape.right.node, QueryEmpty, QueryEmpty),
            QueryEmpty)) &&
        targetAccumulated == accumulated + old(node.add)
      ensures (node != null && shape.QueryBranch? && shape.left.QueryBranch? &&
        shape.left.left.QueryEmpty? && shape.left.right.QueryEmpty? &&
        key < shape.left.node.key &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 >
          old(shape.left.node.priority) &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)) ==>
        result == node && oldCount == 0 &&
        target.key == key && target.left == null &&
        target.right == shape.left.node && node.left == target &&
        target.priority > old(shape.left.node.priority) &&
        shape.left.node.left == null && shape.left.node.right == null &&
        shape.left.node.BucketValid() && shape.left.node.CacheValid() &&
        shape.left.node.priority == old(shape.left.node.priority) &&
        resultShape == QueryBranch(node,
          QueryBranch(target, QueryEmpty,
            QueryBranch(shape.left.node, QueryEmpty, QueryEmpty)),
          shape.right) &&
        targetAccumulated == accumulated + old(node.add)
      ensures node != null ==> node.priority == old(node.priority)
      ensures (node != null &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)) ==>
        result == node
      ensures target.localAdd + target.add + targetAccumulated +
        target.items[oldCount].baseScore == effective
    {
      ShapePathWithinShape(shape, key);
      assert ShapePathNodes(shape, key) <= ShapeNodes(shape);
      assert ShapePathArrays(shape, key) <= ShapeArrays(shape);
      ShapeValidIsLinked(shape);
      var found := this.FindNodeByKey(node, key, shape);
      if found != null {
        assert found in ShapeNodes(shape) && found.key == key;
        target, oldCount, targetAccumulated := this.AddExistingKeyOwned(
          node, key, id, effective, maxCap, accumulated, shape);
        result := node;
        resultShape := shape;
        assert ShapeValid(resultShape);
        ShapeValidIsLinked(shape);
      } else if node != null && key > node.key && node.right != null &&
          node.right.left == null && node.right.right == null &&
          key > node.right.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > node.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority {
        var resultRoot, inserted, scoreOffset, updatedShape :=
          this.AddAtChildLeafRotationOwned(
            node, node.right, key, id, effective, maxCap, accumulated, true, shape);
        result := resultRoot;
        target := inserted;
        oldCount := 0;
        targetAccumulated := scoreOffset;
        resultShape := updatedShape;
      } else if node != null && key < node.key && node.left != null &&
          node.left.left == null && node.left.right == null &&
          key < node.left.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > node.left.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority {
        var resultRoot, inserted, scoreOffset, updatedShape :=
          this.AddAtChildLeafRotationOwned(
            node, node.left, key, id, effective, maxCap, accumulated, false, shape);
        result := resultRoot;
        target := inserted;
        oldCount := 0;
        targetAccumulated := scoreOffset;
        resultShape := updatedShape;
      } else if node != null && key > node.key && node.right != null &&
          node.right.right != null && node.right.right.left == null &&
          node.right.right.right == null && key > node.right.right.key &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 >
            node.right.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.right.priority &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority {
        assert shape.QueryBranch? && shape.node == node;
        assert shape.right.QueryBranch? && shape.right.node == node.right;
        assert shape.right.right.QueryBranch? &&
          shape.right.right.node == node.right.right;
        assert ShapeValid(shape.right.right);
        ShapeValidIsLinked(shape.right.right);
        assert ShapeRoot(shape.right.right.left) == node.right.right.left;
        assert ShapeRoot(shape.right.right.right) == node.right.right.right;
        ShapeRootNullIsEmpty(shape.right.right.left);
        ShapeRootNullIsEmpty(shape.right.right.right);
        assert shape.right.right ==
          QueryBranch(node.right.right, QueryEmpty, QueryEmpty);
        assert node.right.right in ShapePathNodes(shape.right.right, key);
        ShapePathRightSubset(node.right, shape.right.left,
          shape.right.right, key);
        ShapePathRightSubset(node, shape.left, shape.right, key);
        assert node.right.right in ShapePathNodes(shape, key);
        assert !ShapePathPriorityAtLeast(shape, key,
          ((key + 1) * 1103515245 + 12345) % 2147483647);
        var resultRoot, inserted, scoreOffset, updatedShape :=
          this.AddAtRightRightLeafRotationOwned(node, node.right, node.right.right,
            key, id, effective, maxCap, accumulated, shape);
        result := resultRoot;
        target := inserted;
        oldCount := 0;
        targetAccumulated := scoreOffset;
        resultShape := updatedShape;
      } else {
        assert forall n: QueryNode :: n in ShapeNodes(shape) ==> n.key != key;
        if node != null && node.left == null && node.right == null &&
            ((key + 1) * 1103515245 + 12345) % 2147483647 > node.priority {
          var rotatedRoot := this.AddAtLeafWithRotation(
            node, key, id, effective - accumulated, maxCap);
          target := rotatedRoot;
          result := rotatedRoot;
          oldCount := 0;
          targetAccumulated := accumulated;
          if key < node.key {
            resultShape := QueryBranch(rotatedRoot, QueryEmpty,
              QueryBranch(node, QueryEmpty, QueryEmpty));
          } else {
            resultShape := QueryBranch(rotatedRoot,
              QueryBranch(node, QueryEmpty, QueryEmpty), QueryEmpty);
          }
          assert ShapeValid(resultShape);
          assert ShapeOrdered(resultShape);
        } else {
          assert forall n: QueryNode :: n in ShapePathNodes(shape, key) ==>
            ((key + 1) * 1103515245 + 12345) % 2147483647 <= n.priority;
          var resultRoot, inserted, updatedShape, scoreOffset :=
            this.AddNewKeyNoRotationOwned(
              node, key, id, effective, maxCap, accumulated, shape);
          result := resultRoot;
          target := inserted;
          oldCount := 0;
          targetAccumulated := scoreOffset;
          resultShape := updatedShape;
          assert ShapeValid(resultShape);
          ShapeValidIsLinked(updatedShape);
          assert target.localAdd == 0 && target.add == 0;
          assert target.items[0].baseScore + scoreOffset == effective;
        }
      }
    }

    method AddAt(node: QueryNode?, key: int, id: int, effective: int, maxCap: int,
        accumulated: int, ghost shape: QueryShape := QueryEmpty) returns (result: QueryNode)
      requires node == null ||
        (node.BucketValid() && node.CacheValid() && node.count > 0 &&
         node.left != node && node.right != node &&
         (key == node.key || (node.left == null && node.right == null) ||
          (ShapeRoot(shape) == node && ShapeValid(shape) && ShapeOrdered(shape) &&
           ShapeOwned(shape) && ShapeBucketsValid(shape) &&
           (forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)))))
      ensures result.BucketValid() && result.CacheValid()
      ensures (node != null && key != node.key && (old(node.left) != null || old(node.right) != null)) ==>
        exists resultShape: QueryShape, target: QueryNode, oldCount: nat ::
          ShapeRoot(resultShape) == result &&
          ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape) &&
          ShapeBucketsValid(resultShape) &&
          (old(ShapeHeapOrdered(shape)) ==> ShapeHeapOrdered(resultShape)) &&
          (forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0) &&
          target in ShapeNodes(resultShape) && target.key == key &&
          target.count == oldCount + 1 &&
          target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap &&
          target.items[oldCount].baseScore + accumulated +
            ShapeAccumulatedAdd(resultShape, key) == effective &&
          ShapeNodes(resultShape) == ShapeNodes(shape) + {target} &&
          (target !in ShapeNodes(shape) ==> fresh(target) && oldCount == 0) &&
          (forall n: QueryNode :: n in ShapeNodes(shape) ==>
            ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key)))
      ensures node == null ==>
        result.key == key && result.count == 1 &&
        result.items[0] != null && result.items[0].id == id &&
        result.items[0].baseScore + accumulated == effective &&
        result.items[0].maxCap == maxCap &&
        result.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures node != null && key == node.key ==>
        result == node && node.count == old(node.count) + 1 &&
        node.items[old(node.count)] != null &&
        node.items[old(node.count)].id == id &&
        node.items[old(node.count)].baseScore +
          node.localAdd + node.add + accumulated == effective &&
        node.items[old(node.count)].maxCap == maxCap
      ensures (node != null && key < node.key && old(node.left) == null &&
          old(node.right) == null) ==>
        (if ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)
         then result == node && node.left != null && node.left.key == key &&
           node.left.count == 1 && node.left.BucketValid() && node.left.CacheValid() &&
           node.left.items[0] != null && node.left.items[0].id == id &&
           node.left.items[0].baseScore + old(node.add) + accumulated == effective &&
           node.left.items[0].maxCap == maxCap
         else (result.key == key && result.priority > old(node.priority) &&
           result.items[0] != null && result.items[0].id == id &&
           result.items[0].baseScore + result.localAdd + result.add + accumulated == effective &&
           result.items[0].maxCap == maxCap &&
           result.left == null && result.right == node &&
           node.left == null && node.right == null))
      ensures (node != null && key > node.key && old(node.left) == null &&
          old(node.right) == null) ==>
        (if ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)
         then result == node && node.right != null && node.right.key == key &&
           node.right.count == 1 && node.right.BucketValid() && node.right.CacheValid() &&
           node.right.items[0] != null && node.right.items[0].id == id &&
           node.right.items[0].baseScore + old(node.add) + accumulated == effective &&
           node.right.items[0].maxCap == maxCap
         else (result.key == key && result.priority > old(node.priority) &&
           result.items[0] != null && result.items[0].id == id &&
           result.items[0].baseScore + result.localAdd + result.add + accumulated == effective &&
           result.items[0].maxCap == maxCap &&
           result.left == node && result.right == null &&
           node.left == null && node.right == null))
      ensures (node != null && key < node.key && old(node.left) == null &&
          old(node.right) == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)) ==>
        node.add == old(node.add)
      ensures (node != null && key > node.key && old(node.left) == null &&
          old(node.right) == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)) ==>
        node.add == old(node.add)
      ensures (node != null && key < node.key && old(node.left) == null &&
          old(node.right) == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > old(node.priority)) ==>
        node.BucketValid() && node.CacheValid() &&
        node.priority == old(node.priority)
      ensures (node != null && key > node.key && old(node.left) == null &&
          old(node.right) == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > old(node.priority)) ==>
        node.BucketValid() && node.CacheValid() &&
        node.priority == old(node.priority)
      modifies node, ShapeNodes(shape), ShapeArrays(shape),
        if node != null then {node.items} else {}
    {
      if node == null {
        result := new QueryNode(key, id, effective - accumulated, maxCap);
        return;
      }
      if key == node.key {
        this.InsertAtExistingKey(node, id, effective, maxCap, accumulated);
        result := node;
      } else if node.left == null && node.right == null {
        if ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority {
          var inserted: QueryNode;
          if key < node.key {
            inserted := this.InsertNewLeftWithoutRotation(
              node, key, id, effective, maxCap, accumulated + node.add);
          } else {
            inserted := this.InsertNewRightWithoutRotation(
              node, key, id, effective, maxCap, accumulated + node.add);
          }
          assert inserted.key == key && inserted.items[0].id == id;
          result := node;
        } else {
          result := this.AddAtLeafWithRotation(
            node, key, id, effective - accumulated, maxCap);
        }
      } else {
        var newRoot, target, count, resultShape :=
          this.AddAtRecursiveOwned(node, key, id, effective, maxCap, accumulated, shape);
        result := newRoot;
      }
    }

    method AddAtLeafWithRotation(node: QueryNode, key: int, id: int,
        effective: int, maxCap: int) returns (root: QueryNode)
      requires node.left == null && node.right == null
      requires node.BucketValid() && node.CacheValid() && node.count > 0
      requires key != node.key
      requires ((key + 1) * 1103515245 + 12345) % 2147483647 > node.priority
      modifies node
      ensures fresh(root)
      ensures root.key == key && root.priority > node.priority
      ensures root.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures root.BucketValid() && root.CacheValid()
      ensures root.count == 1 && root.items[0] != null
      ensures root.items[0].id == id && root.items[0].maxCap == maxCap
      ensures root.items[0].baseScore + root.localAdd + root.add == effective
      ensures node.BucketValid() && node.CacheValid()
      ensures node.priority == old(node.priority)
      ensures node.count == old(node.count) && node.items == old(node.items)
      ensures node.items[..node.count] == old(node.items[..node.count])
      ensures node.add == 0 && node.localAdd == old(node.localAdd + node.add)
      ensures (key < node.key) ==>
        (root.left == null && root.right == node && node.left == null && node.right == null)
      ensures (key > node.key) ==>
        (root.left == node && root.right == null && node.left == null && node.right == null)
    {
      this.Push(node);
      var inserted := new QueryNode(key, id, effective, maxCap);
      if key < node.key {
        node.left := inserted;
        root := this.RotateRight(node);
      } else {
        node.right := inserted;
        root := this.RotateLeft(node);
      }
    }

    method {:isolate_assertions} Add(key: int, id: int, effective: int, maxCap: int,
        ghost shape: QueryShape := QueryEmpty)
      requires this.root == null ||
        (this.root.BucketValid() && this.root.CacheValid() && this.root.count > 0 &&
         this.root.left != this.root && this.root.right != this.root)
      requires AddUsesSpecialCase(this.root, key) ||
        (ShapeRoot(shape) == this.root && ShapeValid(shape) && ShapeOrdered(shape) &&
         ShapeOwned(shape) && ShapeBucketsValid(shape) &&
         (forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)))
      modifies this, this.root, ShapeNodes(shape), ShapeArrays(shape),
        set node: QueryNode? | node != null && node == this.root :: node.items
      ensures !old(AddUsesSpecialCase(this.root, key)) ==>
        exists resultShape: QueryShape, target: QueryNode, oldCount: nat ::
          ShapeRoot(resultShape) == this.root &&
          ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape) &&
          ShapeBucketsValid(resultShape) &&
          (old(ShapeHeapOrdered(shape)) ==> ShapeHeapOrdered(resultShape)) &&
          (forall n: QueryNode :: n in ShapeNodes(resultShape) ==> n.count > 0) &&
          this.root != null && this.root.add == 0 &&
          target in ShapeNodes(resultShape) && target.key == key &&
          target.count == oldCount + 1 &&
          target.items[oldCount].id == id && target.items[oldCount].maxCap == maxCap &&
          target.items[oldCount].baseScore + ShapeAccumulatedAdd(resultShape, key) == effective &&
          ShapeNodes(resultShape) == ShapeNodes(shape) + {target} &&
          (target !in ShapeNodes(shape) ==> fresh(target) && oldCount == 0) &&
          (forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)) &&
          (forall n: QueryNode :: n in ShapeNodes(resultShape) ==>
            n.items in old(ShapeArrays(shape)) || fresh(n.items)) &&
          (forall n: QueryNode :: n in ShapeNodes(shape) && n != target ==>
            n.items == old(n.items) && n.count == old(n.count) &&
            n.items[..n.count] == old(n.items[..n.count])) &&
          (target in ShapeNodes(shape) ==> (oldCount == old(target.count) &&
            target.items[..oldCount] == old(target.items[..target.count]))) &&
          (forall n: QueryNode :: n in ShapeNodes(shape) ==>
            ShapeAccumulatedAdd(resultShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key)))
      ensures old(this.root) == null ==>
        this.root != null && this.root.BucketValid() && this.root.CacheValid() &&
        this.root.key == key &&
        this.root.count == 1 &&
        this.root.items[0] != null &&
        this.root.items[0].id == id &&
        this.root.items[0].baseScore == effective &&
        this.root.items[0].maxCap == maxCap &&
        this.root.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
      ensures (old(this.root) != null && old(this.root.BucketValid()) &&
        old(this.root.CacheValid()) && old(this.root.count) > 0 &&
        key != old(this.root.key) &&
        (if key < old(this.root.key) then old(this.root.left) == null
         else old(this.root.right) == null) &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(this.root.priority)) ==>
        this.root == old(this.root) &&
        this.root.BucketValid() && this.root.CacheValid() &&
        this.root.key == old(this.root.key) &&
        this.root.priority == old(this.root.priority) &&
        this.root.add == old(this.root.add) &&
        (if key < this.root.key then
          this.root.left != null && this.root.left.key == key &&
            this.root.left.count == 1 && this.root.left.BucketValid() &&
            this.root.left.items[0] != null &&
            this.root.left.items[0].id == id &&
            this.root.left.items[0].baseScore + old(this.root.add) == effective &&
            this.root.left.items[0].maxCap == maxCap &&
            this.root.right == old(this.root.right)
         else
          this.root.right != null && this.root.right.key == key &&
            this.root.right.count == 1 && this.root.right.BucketValid() &&
            this.root.right.items[0] != null &&
            this.root.right.items[0].id == id &&
            this.root.right.items[0].baseScore + old(this.root.add) == effective &&
            this.root.right.items[0].maxCap == maxCap &&
            this.root.left == old(this.root.left))
      ensures (old(this.root) != null && old(this.root.BucketValid()) &&
        old(this.root.CacheValid()) && old(this.root.count) > 0 &&
        key == old(this.root.key)) ==>
        this.root == old(this.root) &&
        this.root.BucketValid() && this.root.CacheValid() &&
        this.root.count == old(this.root.count) + 1 &&
        this.root.key == old(this.root.key) &&
        this.root.priority == old(this.root.priority) &&
        this.root.items[..old(this.root.count)] ==
          old(this.root.items[..this.root.count]) &&
        (this.root.items == old(this.root.items) || fresh(this.root.items)) &&
        (old(this.root.count) == old(this.root.items.Length) ==> fresh(this.root.items)) &&
        (old(this.root.count) < old(this.root.items.Length) ==>
          this.root.items == old(this.root.items)) &&
        this.root.items[old(this.root.count)] != null &&
        fresh(this.root.items[old(this.root.count)]) &&
        this.root.items[old(this.root.count)].id == id &&
        this.root.items[old(this.root.count)].baseScore +
          this.root.localAdd + this.root.add + 0 == effective &&
        this.root.items[old(this.root.count)].maxCap == maxCap &&
        this.root.left == old(this.root.left) &&
        this.root.right == old(this.root.right)
      ensures (old(this.root) != null && old(this.root.BucketValid()) &&
        old(this.root.CacheValid()) && old(this.root.count) > 0 &&
        old(this.root.left) == null && old(this.root.right) == null &&
        key != old(this.root.key) &&
        ((key + 1) * 1103515245 + 12345) % 2147483647 > old(this.root.priority)) ==>
        this.root != null && fresh(this.root) &&
        this.root.key == key && this.root.priority > old(this.root.priority) &&
        this.root.BucketValid() && this.root.CacheValid() &&
        this.root.count == 1 && this.root.items[0] != null &&
        this.root.items[0].id == id && this.root.items[0].maxCap == maxCap &&
        this.root.items[0].baseScore + this.root.localAdd + this.root.add == effective &&
        old(this.root).BucketValid() && old(this.root).CacheValid() &&
        old(this.root).key == old(this.root.key) &&
        old(this.root).items == old(this.root.items) &&
        old(this.root).count == old(this.root.count) &&
        old(this.root).items[..old(this.root).count] ==
          old(this.root.items[..this.root.count]) &&
        old(this.root).add == 0 &&
        old(this.root).localAdd == old(this.root.localAdd + this.root.add) &&
        (if key < old(this.root.key) then
          this.root.left == null && this.root.right == old(this.root)
         else
          this.root.left == old(this.root) && this.root.right == null)
    {
      if this.root == null {
        this.root := new QueryNode(key, id, effective, maxCap);
      } else if key == this.root.key {
        this.InsertAtExistingKey(
          this.root, id, effective, maxCap, 0);
      } else if this.root.left == null && this.root.right == null &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 > this.root.priority {
        this.root := this.AddAtLeafWithRotation(
          this.root, key, id, effective, maxCap);
      } else if ((key < this.root.key && this.root.left == null) ||
                 (key > this.root.key && this.root.right == null)) &&
          ((key + 1) * 1103515245 + 12345) % 2147483647 <= this.root.priority {
        if key < this.root.key {
          var inserted := this.InsertNewLeftWithoutRotation(
            this.root, key, id, effective, maxCap, this.root.add);
        } else {
          var inserted := this.InsertNewRightWithoutRotation(
            this.root, key, id, effective, maxCap, this.root.add);
        }
      } else {
        var target, count, resultShape := this.AddOwned(key, id, effective, maxCap, shape);
      }
    }

  }
}
