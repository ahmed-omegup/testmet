include "QueriesTreap.dfy"

module FastQueriesTreapSmoke {
  import opened FastQueryNodes
  import opened FastQueryShapes
  import opened FastQueriesTreap

  method {:isolate_assertions} VerifyAccumulatedAddTraversal()
  {
    var tree := new QueriesTreap(0);
    ghost var empty := QueryEmpty;
    assert ShapeLinked(empty) && ShapeRoot(empty) == tree.root;
    var accumulated := tree.AccumulatedAddAtKey(10);
    assert accumulated == 0;

    var root := new QueryNode(10, 1, 0, 0);
    var left := new QueryNode(5, 2, 0, 0);
    var right := new QueryNode(20, 3, 0, 0);
    assert root != left && root != right && left != right;
    root.left, root.right := left, right;
    root.add, root.localAdd := 3, 7;
    left.add, left.localAdd := -4, 8;
    right.add, right.localAdd := 6, -2;
    tree.root := root;
    ghost var leftShape := QueryBranch(left, empty, empty);
    ghost var rightShape := QueryBranch(right, empty, empty);
    ghost var shape := QueryBranch(root, leftShape, rightShape);
    assert left.left == null && left.right == null;
    assert right.left == null && right.right == null;
    assert root.left == left && root.right == right;
    assert tree.root == root;
    assert ShapeRoot(leftShape) == left && ShapeRoot(rightShape) == right;
    assert ShapeLinked(leftShape) && ShapeLinked(rightShape);
    assert ShapeRoot(shape) == root;
    assert ShapeLinked(shape) && ShapeRoot(shape) == tree.root;
    assert ShapeAccumulatedAdd(shape, 10) == 10;
    assert ShapeAccumulatedAdd(shape, 5) == 7;
    assert ShapeAccumulatedAdd(shape, 20) == 7;
    assert ShapeAccumulatedAdd(leftShape, 6) == -4;
    assert ShapeAccumulatedAdd(rightShape, 25) == 6;
    assert ShapeAccumulatedAdd(shape, 6) == -1;
    assert ShapeAccumulatedAdd(shape, 25) == 9;
    accumulated := tree.AccumulatedAddAtKey(10);
    assert accumulated == 10;
    accumulated := tree.AccumulatedAddAtKey(5);
    assert accumulated == 7;
    accumulated := tree.AccumulatedAddAtKey(20);
    assert accumulated == 7;
    accumulated := tree.AccumulatedAddAtKey(6);
    assert accumulated == -1;
    accumulated := tree.AccumulatedAddAtKey(25);
    assert accumulated == 9;
  }

  method VerifyBucketGrowth(node: QueryNode)
    requires node.BucketValid() && node.count == node.items.Length
    modifies node, node.items
  {
    ghost var before := node.items[..node.count];
    ghost var size := node.count;
    node.Insert(4, -10, 6);
    assert node.count == size + 1 && node.items[..size] == before;
    assert node.items[size].id == 4 && node.items[size].baseScore == -10;
    assert node.BucketValid();
  }

  method VerifyDuplicateRemoval(node: QueryNode)
    requires node.BucketValid() && node.count == 2
    requires node.items[0].id == 1 && node.items[1].id == 1
    modifies node, node.items
  {
    ghost var second := node.items[1];
    node.Delete(1);
    assert node.count == 1 && node.items[0] == second;
    assert node.localMax == second.baseScore && node.localCap == second.maxCap;
    node.Delete(99);
    assert node.count == 1 && node.items[0] == second;
    node.Delete(1);
    assert node.count == 0 && node.BucketValid();
  }

  method {:isolate_assertions} VerifyCachePropagation()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 1, 4, 8);
    var left := new QueryNode(5, 2, 9, 7);
    var right := new QueryNode(20, 3, -2, 12);
    root.left := left;
    root.right := right;
    root.add := -3;
    tree.Pull(root);
    assert root.subtreeMax == 6 && root.subtreeCap == 12 && root.CacheValid();
    tree.Push(root);
    assert root.add == 0 && root.localAdd == -3;
    assert left.add == -3 && left.subtreeMax == 6;
    assert right.add == -3 && right.subtreeMax == -5;
    assert root.CacheValid() && left.CacheValid() && right.CacheValid();
    root.CachePrunes(13, 0, 0);
    assert left.subtreeCap < 13 && right.subtreeCap < 13;
    root.add := 5;
    tree.Pull(root);
    tree.Push(root);
    assert root.localAdd == 2 && left.add == 2 && right.add == 2;
    assert root.subtreeMax == 11 && root.subtreeCap == 12;
    assert root.CacheValid() && left.CacheValid() && right.CacheValid();
    root.CachePrunes(1, 11, 0);
    assert left.subtreeMax <= 11 && right.subtreeMax <= 11;
    var grandchild := new QueryNode(1, 4, 20, 15);
    left.left := grandchild;
    tree.Pull(left);
    root.add := -4;
    tree.Pull(root);
    tree.Push(root);
    assert root.CacheValid() && left.CacheValid() && grandchild.CacheValid();
    assert left.add == -2 && grandchild.add == 0;
    assert root.subtreeMax == 18 && root.subtreeCap == 15;
    tree.Push(grandchild);
    assert grandchild.CacheValid() && grandchild.add == 0;
  }

  method VerifyOwnedPush(tree: QueriesTreap, root: QueryNode, left: QueryNode,
      right: QueryNode, grandchild: QueryNode, ghost shape: QueryShape)
    requires shape == QueryBranch(root,
      QueryBranch(left, QueryBranch(grandchild, QueryEmpty, QueryEmpty), QueryEmpty),
      QueryBranch(right, QueryEmpty, QueryEmpty))
    requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires root.add == 3 && root.localAdd == 0
    requires left.add == -4 && right.add == 6 && grandchild.add == 5
    requires grandchild.BucketValid() && grandchild.count > 0
    requires grandchild.items[0].baseScore == 30
    requires grandchild.localAdd == 0
    modifies root, left, right
  {
    ghost var before := ShapeAccumulatedAdd(shape, grandchild.key);
    tree.PushOwned(root, shape);
    assert ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape);
    assert ShapeBucketsValid(shape);
    assert grandchild.key < root.key;
    assert ShapeAccumulatedAdd(shape, grandchild.key) == before;
    assert root.add == 0 && root.localAdd == 3;
    assert left.add == -1 && right.add == 9 && grandchild.add == 5;
    assert grandchild.items[0].baseScore + grandchild.localAdd +
      grandchild.add + left.add + root.add == 34;
    assert root.CacheValid() && left.CacheValid() && right.CacheValid();
    assert ShapeValid(shape.left.left);
    assert grandchild.CacheValid();
  }

  method VerifyOwnedRightRotation(tree: QueriesTreap, node: QueryNode,
      ghost shape: QueryShape, key: int)
    requires shape.QueryBranch? && shape.node == node && shape.left.QueryBranch?
    requires node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(shape.right)
    requires node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right)
    requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
    requires ShapeValid(shape.left) && ShapeValid(shape.right)
    requires ShapeOrdered(shape) && ShapeOwned(shape) && ShapeBucketsValid(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires node.add == 0 && shape.left.node.add == 0
    requires shape.left.node.priority > node.priority
    modifies node, node.left
  {
    ghost var before := ShapeAccumulatedAdd(shape, key);
    ghost var nodes := ShapeNodes(shape);
    var root, rotated := tree.RotateRightOwned(node, shape);
    assert ShapeRoot(rotated) == root && ShapeNodes(rotated) == nodes;
    assert ShapeValid(rotated) && ShapeOrdered(rotated);
    assert ShapeOwned(rotated) && ShapeBucketsValid(rotated);
    assert ShapeAccumulatedAdd(rotated, key) == before;
  }

  method VerifyOwnedLeftRotation(tree: QueriesTreap, node: QueryNode,
      ghost shape: QueryShape, key: int)
    requires shape.QueryBranch? && shape.node == node && shape.right.QueryBranch?
    requires node.left == ShapeRoot(shape.left) && node.right == ShapeRoot(shape.right)
    requires node !in ShapeNodes(shape.left) && node !in ShapeNodes(shape.right)
    requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
    requires ShapeValid(shape.left) && ShapeValid(shape.right)
    requires ShapeOrdered(shape) && ShapeOwned(shape) && ShapeBucketsValid(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires node.add == 0 && shape.right.node.add == 0
    requires shape.right.node.priority > node.priority
    modifies node, node.right
  {
    ghost var before := ShapeAccumulatedAdd(shape, key);
    ghost var nodes := ShapeNodes(shape);
    var root, rotated := tree.RotateLeftOwned(node, shape);
    assert ShapeRoot(rotated) == root && ShapeNodes(rotated) == nodes;
    assert ShapeValid(rotated) && ShapeOrdered(rotated);
    assert ShapeOwned(rotated) && ShapeBucketsValid(rotated);
    assert ShapeAccumulatedAdd(rotated, key) == before;
  }

  method {:isolate_assertions} VerifyGeneralOwnedInsertion()
  {
    var tree := new QueriesTreap(0);
    ghost var shape := QueryEmpty;
    var first, count1, shape1 := tree.AddOwned(3, 10, 4, 8, shape);
    assert count1 == 0 && first.items[0].id == 10;
    assert ShapeHeapOrdered(shape1);
    ghost var firstEntry := first.items[0];
    ghost var firstOffset := ShapeAccumulatedAdd(shape1, 3);

    var second, count2, shape2 := tree.AddOwned(1, 11, 30, 15, shape1);
    assert count2 == 0 && second.items[0].id == 11;
    assert ShapeHeapOrdered(shape2);
    assert first.items[0] == firstEntry;
    assert ShapeAccumulatedAdd(shape2, 3) == firstOffset;
    ghost var secondEntry := second.items[0];
    ghost var secondOffset := ShapeAccumulatedAdd(shape2, 1);

    var third, count3, shape3 := tree.AddOwned(0, 12, 6, 20, shape2);
    assert count3 == 0 && third.items[0].id == 12;
    assert ShapeHeapOrdered(shape3);
    assert first.key == 3 && second.key == 1 && third.key == 0;
    assert first in ShapeNodes(shape2) && second in ShapeNodes(shape2);
    assert first != third && second != third;
    assert ShapeAccumulatedAdd(shape3, 3) == firstOffset;
    assert ShapeAccumulatedAdd(shape3, 1) == secondOffset;
    assert firstEntry.baseScore + ShapeAccumulatedAdd(shape3, 3) == 4;
    assert secondEntry.baseScore + ShapeAccumulatedAdd(shape3, 1) == 30;
    assert third.items[0].baseScore + ShapeAccumulatedAdd(shape3, 0) == 6;

    var fourth, count4, shape4 := tree.AddOwned(1, 13, 40, 25, shape3);
    assert ShapeHeapOrdered(shape4);
    assert fourth.items[count4].baseScore + ShapeAccumulatedAdd(shape4, 1) == 40;
    expect tree.root.key == 0;
    expect fourth == second && fourth.count == 2;
    expect first.items[0].id == 10 && second.items[0].id == 11;
    expect second.items[1].id == 13 && third.items[0].id == 12;
  }

  method {:isolate_assertions} VerifyHeapRebalancing(isLeft: bool, rotates: bool)
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 1, 0, 20);
    var child := new QueryNode(if isLeft then 5 else 15, 2, 0, 20);
    root.priority := 10;
    child.priority := if rotates then 11 else 10;
    if isLeft {
      root.left := child;
    } else {
      root.right := child;
    }
    ghost var leaf := QueryBranch(child, QueryEmpty, QueryEmpty);
    ghost var shape := if isLeft then QueryBranch(root, leaf, QueryEmpty)
      else QueryBranch(root, QueryEmpty, leaf);
    assert ShapeValid(leaf) && ShapeHeapOrdered(leaf);
    assert ShapeValid(shape.left) && ShapeValid(shape.right);
    assert ShapeOrdered(leaf) && ShapeOrdered(QueryEmpty);
    assert ShapeOrdered(shape.left) && ShapeOrdered(shape.right);
    assert ShapeOrdered(shape) && ShapeOwned(shape) && ShapeBucketsValid(shape);
    assert ShapeHeapRebalanceReady(shape, isLeft);
    var result, resultShape := tree.RebalanceAfterInsertOwned(root, isLeft, shape);
    assert ShapeRoot(resultShape) == result && ShapeHeapOrdered(resultShape);
    assert ShapeNodes(resultShape) == {root, child};
  }

  method VerifyPublicGeneralAdd(tree: QueriesTreap, key: int, id: int,
      effective: int, maxCap: int, ghost shape: QueryShape)
    requires ShapeRoot(shape) == tree.root
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeHeapOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
    requires !AddUsesSpecialCase(tree.root, key)
    modifies tree, ShapeNodes(shape), ShapeArrays(shape)
  {
    assert shape.QueryBranch? && shape.node == tree.root;
    tree.Add(key, id, effective, maxCap, shape);
    ghost var resultShape, target, count :|
      ShapeRoot(resultShape) == tree.root &&
      ShapeValid(resultShape) && ShapeOrdered(resultShape) && ShapeOwned(resultShape) &&
      ShapeBucketsValid(resultShape) && ShapeHeapOrdered(resultShape) &&
      target in ShapeNodes(resultShape) && target.key == key &&
      target.count == count + 1 &&
      target.BucketValid() && 0 <= count < target.items.Length && target.items[count] != null &&
      target.items[count].id == id && target.items[count].maxCap == maxCap &&
      target.items[count].baseScore + ShapeAccumulatedAdd(resultShape, key) == effective &&
      ShapeNodes(resultShape) == ShapeNodes(shape) + {target};
    assert ShapeValid(resultShape) && ShapeOwned(resultShape);
  }

  method {:isolate_assertions} VerifySubtreeAddThenInsert(tree: QueriesTreap,
      node: QueryNode, key: int, id: int, score: int, cap: int, delta: int,
      ghost shape: QueryShape)
    requires tree.root == node && ShapeRoot(shape) == node
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
    requires exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key
    modifies tree, ShapeNodes(shape), ShapeArrays(shape)
  {
    ghost var before := ShapeAccumulatedAdd(shape, key);
    tree.ApplySubtreeAddOwned(node, delta, shape);
    assert ShapeAccumulatedAdd(shape, key) == before + delta;
    var target, count, resultShape := tree.AddOwned(key, id, score, cap, shape);
    assert ShapeHeapOrdered(resultShape);
    assert ShapeAccumulatedAdd(resultShape, key) == before + delta;
    assert target.items[count].baseScore + before + delta == score;
  }

  method VerifyGeneralAddAt(tree: QueriesTreap, node: QueryNode, key: int,
      id: int, score: int, cap: int, accumulated: int, ghost shape: QueryShape)
    requires ShapeRoot(shape) == node
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
    requires key != node.key && (node.left != null || node.right != null)
    modifies ShapeNodes(shape), ShapeArrays(shape)
  {
    assert shape.QueryBranch? && shape.node == node;
    var root := tree.AddAt(node, key, id, score, cap, accumulated, shape);
    ghost var updated :| ShapeRoot(updated) == root &&
      ShapeValid(updated) && ShapeOrdered(updated) && ShapeOwned(updated) &&
      ShapeBucketsValid(updated) && ShapeHeapOrdered(updated);
    assert ShapeRoot(updated) == root && ShapeHeapOrdered(updated);
  }

  method VerifySplit(tree: QueriesTreap, node: QueryNode?, key: int, ghost shape: QueryShape)
    requires ShapeRoot(shape) == node
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    modifies ShapeNodes(shape)
  {
    var low, high := tree.Split(node, key, shape);
    ghost var lowShape := ShapeSplitLow(shape, key);
    ghost var highShape := ShapeSplitHigh(shape, key);
    assert ShapeRoot(lowShape) == low && ShapeRoot(highShape) == high;
    assert ShapeValid(lowShape) && ShapeValid(highShape);
    assert ShapeHeapOrdered(lowShape) && ShapeHeapOrdered(highShape);
    assert ShapeNodes(lowShape) * ShapeNodes(highShape) == {};
    assert ShapeNodes(lowShape) + ShapeNodes(highShape) == ShapeNodes(shape);
    assert forall n: QueryNode :: n in ShapeNodes(lowShape) ==>
      ShapeAccumulatedAdd(lowShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key));
    assert forall n: QueryNode :: n in ShapeNodes(highShape) ==>
      ShapeAccumulatedAdd(highShape, n.key) == old(ShapeAccumulatedAdd(shape, n.key));
  }

  method {:isolate_assertions} VerifySplitThenPushMergeRoots(tree: QueriesTreap,
      node: QueryNode?, key: int, ghost shape: QueryShape)
    requires ShapeRoot(shape) == node
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires ShapeSplitLow(shape, key).QueryBranch? &&
      ShapeSplitHigh(shape, key).QueryBranch?
    modifies ShapeNodes(shape)
  {
    ShapeSplitMergePreconditions(shape, key);
    label BeforeSplit:
    var low, high := tree.Split(node, key, shape);
    ghost var lowShape := ShapeSplitLow(shape, key);
    ghost var highShape := ShapeSplitHigh(shape, key);
    assert ShapeArrays(lowShape) == old@BeforeSplit(ShapeArrays(lowShape));
    assert ShapeArrays(highShape) == old@BeforeSplit(ShapeArrays(highShape));
    assert ShapeArrays(lowShape) * ShapeArrays(highShape) == {};
    assert low != null && high != null;
    label BeforePush:
    tree.PushMergeRootsOwned(low, high, lowShape, highShape);
    assert low.add == 0 && high.add == 0;
    assert ShapeValid(lowShape) && ShapeValid(highShape);
    assert ShapeArrays(lowShape) * ShapeArrays(highShape) == {};
    assert forall n: QueryNode :: n in ShapeNodes(lowShape) ==>
      ShapeAccumulatedAdd(lowShape, n.key) == old@BeforePush(ShapeAccumulatedAdd(lowShape, n.key));
    assert forall n: QueryNode :: n in ShapeNodes(highShape) ==>
      ShapeAccumulatedAdd(highShape, n.key) == old@BeforePush(ShapeAccumulatedAdd(highShape, n.key));
  }

  method {:isolate_assertions} VerifySplitThenMergeOwned(tree: QueriesTreap,
      node: QueryNode?, key: int, ghost shape: QueryShape)
    requires ShapeRoot(shape) == node
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    modifies ShapeNodes(shape)
  {
    ShapeSplitMergePreconditions(shape, key);
    label BeforeSplit:
    var low, high := tree.Split(node, key, shape);
    ghost var lowShape := ShapeSplitLow(shape, key);
    ghost var highShape := ShapeSplitHigh(shape, key);
    assert ShapeArrays(lowShape) == old@BeforeSplit(ShapeArrays(lowShape));
    assert ShapeArrays(highShape) == old@BeforeSplit(ShapeArrays(highShape));
    var merged, joined := tree.MergeOwned(low, high, lowShape, highShape);
    assert ShapeValid(joined) && ShapeOrdered(joined) && ShapeOwned(joined);
    assert ShapeBucketsValid(joined) && ShapeHeapOrdered(joined);
    assert ShapeNodes(joined) == ShapeNodes(shape);
  }

  method {:isolate_assertions} VerifyPublicRangeThenRemove(tree: QueriesTreap,
      ghost shape: QueryShape, key: int, delta: int, removeKey: int, id: int)
    requires ShapeRoot(shape) == tree.root
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeBucketsValid(shape) && ShapeHeapOrdered(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0 && allocated(n)
    modifies tree, ShapeNodes(shape), ShapeArrays(shape)
  {
    label BeforeRange:
    tree.RangeAddKeysGreaterThan(key, delta, shape);
    ghost var updated: QueryShape :|
      ShapeRoot(updated) == tree.root && ShapeNodes(updated) == ShapeNodes(shape) &&
      ShapeValid(updated) && ShapeOrdered(updated) && ShapeOwned(updated) &&
      ShapeBucketsValid(updated) && ShapeHeapOrdered(updated) &&
      (forall n: QueryNode :: n in ShapeNodes(updated) ==> n.count > 0 && allocated(n)) &&
      (forall n: QueryNode :: n in ShapeNodes(shape) ==>
        ShapeAccumulatedAdd(updated, n.key) ==
          old@BeforeRange(ShapeAccumulatedAdd(shape, n.key)) + (if key < n.key then delta else 0));
    label BeforeRemove:
    tree.Remove(removeKey, id, updated);
    ghost var remaining: QueryShape :|
      ShapeRoot(remaining) == tree.root && ShapeNodes(remaining) <= ShapeNodes(updated) &&
      ShapeValid(remaining) && ShapeOrdered(remaining) && ShapeOwned(remaining) &&
      ShapeBucketsValid(remaining) && ShapeHeapOrdered(remaining) &&
      (forall n: QueryNode :: n in ShapeNodes(remaining) ==> n.count > 0 && allocated(n)) &&
      (forall n: QueryNode :: n in ShapeNodes(updated) && n.key == removeKey ==>
        ((n in ShapeNodes(remaining)) <==> n.count > 0) &&
        RemovedFrom(old@BeforeRemove(n.items[..n.count]), n.items[..n.count], id)) &&
      (forall n: QueryNode :: n in ShapeNodes(remaining) ==>
        ShapeAccumulatedAdd(remaining, n.key) == old@BeforeRemove(ShapeAccumulatedAdd(updated, n.key)));
    assert ShapeNodes(remaining) <= ShapeNodes(shape);
  }

  method VerifyPersistentWitness()
  {
    var owned := new OwnedQueriesTreap(0);
    var first := owned.Add(10, 1, 5, 30);
    var second := owned.Add(20, 2, 8, 30);
    owned.RangeAddKeysGreaterThan(10, -3);
    owned.Remove(10, 99);
    owned.Remove(10, 1);
    owned.Remove(20, 2);
    assert owned.Valid();
  }

  method {:isolate_assertions} VerifyCollectionResults()
  {
    var tree := new QueriesTreap(0);
    var ids := tree.CollectForValue(10, 0, QueryEmpty);
    assert ids == [];
    var first := new QueryNode(10, 1, 5, 20);
    tree.root := first;
    ghost var shape := QueryBranch(first, QueryEmpty, QueryEmpty);
    assert ShapeValid(shape) && ShapeBucketsValid(shape);
    assert first.items[..first.count] == [first.items[0]];
    assert first.add == 0 && first.localAdd == 0 && first.key == 10;
    assert first.items[0].id == 1 && first.items[0].baseScore == 5 && first.items[0].maxCap == 20;
    assert BucketMatchIds(first.items[..first.count], 10, 4, 0) == [1] by {
      reveal BucketMatchIds();
    }
    assert ShapeMatchIds(shape, 10, 4, 0) == [1] by {
      reveal ShapeMatchIds();
      reveal BucketMatchIds();
    }
    label BeforeCollection:
    ids := tree.CollectForValue(10, 4, shape);
    assert unchanged@BeforeCollection(first, first.items);
    assert ids == [1];
    assert BucketMatchIds(first.items[..first.count], 10, 5, 0) == [] by {
      reveal BucketMatchIds();
    }
    assert ShapeMatchIds(shape, 10, 5, 0) == [] by {
      reveal ShapeMatchIds();
      reveal BucketMatchIds();
    }
    label BeforeSecondCollection:
    ids := tree.CollectForValue(10, 5, shape);
    assert unchanged@BeforeSecondCollection(first, first.items);
    assert ids == [];
    assert BucketMatchIds(first.items[..first.count], 21, 0, 0) == [] by {
      reveal BucketMatchIds();
    }
    assert ShapeMatchIds(shape, 21, 0, 0) == [] by {
      reveal ShapeMatchIds();
      reveal BucketMatchIds();
    }
    ids := tree.CollectForValue(21, 0, shape);
    assert ids == [];
  }

  method {:isolate_assertions} VerifyMergeGraft(isLeft: bool)
  {
    var tree := new QueriesTreap(0);
    var node := new QueryNode(10, 1, 4, 20);
    var child := new QueryNode(if isLeft then 5 else 15, 2, 9, 25);
    node.priority, child.priority := 10, 5;
    node.add, node.localAdd := 3, 1;
    child.add, child.localAdd := -4, 2;
    tree.Pull(child);
    ghost var childShape := QueryBranch(child, QueryEmpty, QueryEmpty);
    ghost var joined := if isLeft then QueryBranch(node, childShape, QueryEmpty)
      else QueryBranch(node, QueryEmpty, childShape);
    assert node.items != child.items;
    assert ShapeOrdered(childShape) && ShapeHeapOrdered(childShape);
    if isLeft {
      assert joined == QueryBranch(node, childShape, QueryEmpty);
      assert child.key < node.key;
    } else {
      assert joined == QueryBranch(node, QueryEmpty, childShape);
      assert node.key < child.key;
    }
    assert ShapeOrdered(joined) && ShapeOwned(joined) && ShapeBucketsValid(joined);
    assert ShapeHeapOrdered(joined);
    tree.LinkMergeChildOwned(node, isLeft, child, joined);
    assert ShapeValid(joined) && ShapeHeapOrdered(joined);
    assert ShapeAccumulatedAdd(joined, node.key) == 4;
    assert ShapeAccumulatedAdd(joined, child.key) == 1;
    expect (if isLeft then node.left == child else node.right == child);
    expect node.subtreeMax == 10 && node.subtreeCap == 25;
  }

  // Runtime-only sanity check of the compiled output; split correctness for any
  // shape and key is proved by VerifySplit and the VerifySplitThen* methods.
  method {:verify false} CheckSplitRuntime(key: int) {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 1, 4, 20);
    var left := new QueryNode(5, 2, 9, 20);
    var right := new QueryNode(20, 3, -2, 20);
    root.priority, left.priority, right.priority := 10, 5, 4;
    root.add, root.localAdd := 3, 1;
    left.add, left.localAdd := -4, 2;
    right.add, right.localAdd := 6, -2;
    root.left, root.right := left, right;
    tree.Pull(left);
    tree.Pull(right);
    tree.Pull(root);
    ghost var shape := QueryBranch(root, QueryBranch(left, QueryEmpty, QueryEmpty),
      QueryBranch(right, QueryEmpty, QueryEmpty));
    var low, high := tree.Split(root, key, shape);
    expect (low == null) == (key < 5);
    expect (high == null) == (key >= 20);
    if low != null && high != null {
      tree.PushMergeRootsOwned(low, high, ShapeSplitLow(shape, key), ShapeSplitHigh(shape, key));
    }
    tree.root := if key >= 5 then low else high;
    var leftOffset := tree.AccumulatedAddAtKey(5);
    expect leftOffset == 1;
    tree.root := if key >= 10 then low else high;
    var rootOffset := tree.AccumulatedAddAtKey(10);
    expect rootOffset == 4;
    tree.root := if key >= 20 then low else high;
    var rightOffset := tree.AccumulatedAddAtKey(20);
    expect rightOffset == 7;
  }

  method {:isolate_assertions} VerifySameKeyInsertion()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 1, 4, 8);
    var left := new QueryNode(5, 2, 9, 7);
    var right := new QueryNode(20, 3, -2, 12);
    assert root != left && root != right && left != right;
    root.left, root.right := left, right;
    root.add, root.localAdd := -3, 2;
    tree.Pull(root);
    assert root.CacheValid() && root.BucketValid();
    tree.InsertAtExistingKey(root, 9, 30, 15, 4);
    assert root.count == 2 && root.items[1].id == 9;
    assert root.items[1].baseScore == 27 && root.items[1].maxCap == 15;
    assert root.items[1].baseScore + root.localAdd + root.add + 4 == 30;
    assert root.left == left && root.right == right;
    assert root.subtreeMax == 26 && root.subtreeCap == 15;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyNewLeftInsertionWithoutRotation()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(3, 1, 4, 8);
    root.add, root.localAdd := -3, 2;
    tree.Pull(root);
    assert root.BucketValid() && root.CacheValid();
    assert ((1 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority;
    var inserted := tree.InsertNewLeftWithoutRotation(root, 1, 2, 30, 15, -3);
    assert root.left == inserted && root.right == null;
    assert inserted.key == 1 && inserted.items[0].baseScore == 33;
    assert inserted.items[0].baseScore - 3 == 30;
    assert inserted.priority <= root.priority;
    assert root.subtreeMax == 30 && root.subtreeCap == 15;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyNewRightInsertionWithoutRotation()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(0, 1, 4, 8);
    root.add, root.localAdd := -3, 2;
    tree.Pull(root);
    assert root.BucketValid() && root.CacheValid();
    assert ((1 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority;
    var inserted := tree.InsertNewRightWithoutRotation(root, 1, 3, 30, 15, -3);
    assert root.right == inserted && root.left == null;
    assert inserted.key == 1 && inserted.items[0].baseScore == 33;
    assert inserted.items[0].baseScore - 3 == 30;
    assert inserted.priority <= root.priority;
    assert root.subtreeMax == 30 && root.subtreeCap == 15;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyTwoLevelNoRotationInsertion()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(-2, 1, 4, 8);
    var child := new QueryNode(1, 2, 9, 7);
    assert root != child;
    root.left := child;
    root.add := -2;
    child.add := 5;
    tree.Pull(child);
    tree.Pull(root);
    assert root.BucketValid() && root.CacheValid();
    assert child.BucketValid() && child.CacheValid();
    assert 12345 <= child.priority && child.priority <= root.priority;

    var inserted := tree.InsertNewLeftWithoutRotation(
      child, -1, 3, 30, 15, root.add + child.add);
    assert inserted.priority <= child.priority && inserted.priority <= root.priority;
    assert inserted.items[0].baseScore + child.add + root.add == 30;
    assert child.CacheValid() && child.BucketValid();

    tree.Pull(root);
    assert root.left == child && child.left == inserted;
    assert root.subtreeMax == 30 && root.subtreeCap == 15;
    assert root.CacheValid() && root.BucketValid();
  }

  method VerifyPublicAddEmpty(tree: QueriesTreap)
    requires tree.root == null
    modifies tree
  {
    tree.Add(3, 10, 4, 8);
    assert tree.root != null && tree.root.key == 3;
    assert tree.root.count == 1 && tree.root.items[0].id == 10;
    assert tree.root.BucketValid() && tree.root.CacheValid();
  }

  method VerifyPublicAddLeaf(tree: QueriesTreap, root: QueryNode)
    requires tree.root == root
    requires root.key == 3
    requires root.BucketValid() && root.CacheValid() && root.count > 0
    requires root.left == null && root.right == null
    requires root.left != root && root.right != root
    requires ((1 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies tree, root, root.items
  {
    tree.Add(1, 11, 30, 15);
    assert tree.root == root;
    assert root.key == 3 && root.left != null && root.left.key == 1;
    assert root.left.items[0].id == 11;
    assert root.left.items[0].baseScore + root.add == 30;
    assert root.left.items[0].maxCap == 15;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyPublicAddSameKeyLeaf(tree: QueriesTreap, root: QueryNode)
    requires tree.root == root
    requires root.key == 3
    requires root.BucketValid() && root.CacheValid() && root.count == 1
    requires root.items[0] != null && root.items[0].id == 10
    requires root.left == null && root.right == null
    requires root.left != root && root.right != root
    modifies tree, root, root.items
  {
    tree.Add(3, 11, 30, 15);
    assert tree.root == root;
    assert root.key == 3 && root.count == 2;
    assert root.items[0].id == 10;
    assert root.items[1].id == 11;
    assert root.items[1].baseScore + root.localAdd + root.add == 30;
    assert root.items[1].maxCap == 15;
    assert root.left == null && root.right == null;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyPublicAddSameKeyBranch(tree: QueriesTreap, root: QueryNode, child: QueryNode)
    requires tree.root == root
    requires root.key == 3 && root.left == child && root.right == null
    requires root.BucketValid() && root.CacheValid() && root.count == 1
    requires root.items[0] != null && root.items[0].id == 10
    requires root.left != root && root.right != root && root.left != root.right
    requires child.BucketValid() && child.CacheValid()
    modifies tree, root, root.items
  {
    tree.Add(3, 12, 30, 15);
    assert tree.root == root;
    assert root.count == 2 && root.key == 3;
    assert root.items[0].id == 10 && root.items[1].id == 12;
    assert root.items[1].baseScore + root.localAdd + root.add == 30;
    assert root.left == child && root.right == null;
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyPublicAddBucketOwnership(tree: QueriesTreap, root: QueryNode)
    requires tree.root == root && root.BucketValid() && root.CacheValid()
    requires root.count > 0 && root.left != root && root.right != root
    modifies tree, root, root.items
  {
    ghost var before := root.items;
    ghost var size := root.count;
    ghost var capacity := before.Length;
    tree.Add(root.key, 42, 30, 15);
    assert tree.root == root && root.count == size + 1;
    assert fresh(root.items[size]);
    if size == capacity {
      assert fresh(root.items);
    } else {
      assert root.items == before;
    }
  }

  method VerifyPublicAddLeafRotation(tree: QueriesTreap, root: QueryNode, key: int)
    requires tree.root == root && root.left == null && root.right == null
    requires root.BucketValid() && root.CacheValid() && root.count > 0
    requires key != root.key
    requires ((key + 1) * 1103515245 + 12345) % 2147483647 > root.priority
    modifies tree, root, root.items
  {
    ghost var originalScore := root.items[0].baseScore + root.localAdd + root.add;
    tree.Add(key, 12, 30, 15);
    assert tree.root != null && tree.root != root;
    assert tree.root.key == key && tree.root.items[0].id == 12;
    assert tree.root.items[0].baseScore + tree.root.localAdd + tree.root.add == 30;
    assert root.items[0].baseScore + root.localAdd + root.add == originalScore;
    assert root.BucketValid() && root.CacheValid();
    assert tree.root.BucketValid() && tree.root.CacheValid();
    if key < root.key {
      assert tree.root.right == root && tree.root.left == null;
    } else {
      assert tree.root.left == root && tree.root.right == null;
    }
  }

  method VerifyPublicAddMissingChild(tree: QueriesTreap, root: QueryNode, key: int)
    requires tree.root == root && root.BucketValid() && root.CacheValid() && root.count > 0
    requires root.left != root && root.right != root
    requires key != root.key
    requires if key < root.key then root.left == null else root.right == null
    requires ((key + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies tree, root, root.items
  {
    ghost var oldLeft := root.left;
    ghost var oldRight := root.right;
    tree.Add(key, 17, 30, 15);
    assert tree.root == root && root.BucketValid() && root.CacheValid();
    if key < root.key {
      assert root.left != null && root.left.key == key && root.left.items[0].id == 17;
      assert root.left.items[0].baseScore + root.add == 30 && root.right == oldRight;
    } else {
      assert root.right != null && root.right.key == key && root.right.items[0].id == 17;
      assert root.right.items[0].baseScore + root.add == 30 && root.left == oldLeft;
    }
  }

  method VerifyRotationWithStaleCaches()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(1, 1, 4, 8);
    var pivot := new QueryNode(0, 2, 9, 12);
    root.left := pivot;
    root.subtreeMax := -100;
    pivot.subtreeCap := -100;
    assert !root.CacheValid() && !pivot.CacheValid();
    var result := tree.RotateRight(root);
    assert result == pivot && result.right == root;
    assert root.CacheValid() && pivot.CacheValid();
    assert root.subtreeMax == 4 && pivot.subtreeMax == 9;
    assert root.subtreeCap == 8 && pivot.subtreeCap == 12;
  }

  method VerifyTreePruning(tree: QueriesTreap, root: QueryNode, ghost shape: QueryShape)
    requires ShapeValid(shape) && ShapeRoot(shape) == root
    requires ShapeBucketsValid(shape)
    requires root.subtreeMax == 18 && root.subtreeCap == 15
    modifies root, root.left, root.right
  {
    ShapePrunes(shape, 16, -100, 0);
    assert !ShapeHasMatch(shape, 16, -100, 0);
    ShapePrunes(shape, 10, 18, 0);
    assert !ShapeHasMatch(shape, 10, 18, 0);
    ShapePushPreconditions(shape);
    tree.Push(root);
  }

  method VerifyConcreteTreePruning()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 1, 4, 8);
    var left := new QueryNode(5, 2, 9, 15);
    var right := new QueryNode(20, 3, 12, 30);
    assert root != left && root != right && left != right;
    root.left, root.right := left, right;
    tree.Pull(root);
    assert left.BucketValid() && left.CacheValid() && right.BucketValid() && right.CacheValid();
    assert root.BucketValid() && root.CacheValid();
    ghost var shape := QueryBranch(root, QueryBranch(left, QueryEmpty, QueryEmpty),
      QueryBranch(right, QueryEmpty, QueryEmpty));
    assert ShapeNodes(QueryEmpty) == {};
    assert ShapeNodes(shape.left) == {left};
    assert ShapeNodes(shape.right) == {right} by { reveal ShapeNodes(); }
    assert ShapeValid(shape.left) && ShapeValid(shape.right);
    assert ShapeBucketsValid(shape);
    assert ShapeOrdered(shape.left) && ShapeOrdered(shape.right);
    assert ShapeValid(shape) && ShapeOrdered(shape);
    assert ShapeHasMatch(shape, 8, 8, 0);
    ShapeSkipRight(shape, 8, 8, 0);
    assert ShapeHasMatch(shape.left, 8, 8, 0);
    ShapePrunes(shape, 31, 0, 0);
    assert !ShapeHasMatch(shape, 31, 0, 0);
    ShapePrunes(shape, 8, 12, 0);
    assert !ShapeHasMatch(shape, 8, 12, 0);
  }

  method VerifyOwnedRecursiveInsertion(ownedTree: QueriesTreap, ownedRoot: QueryNode,
      ownedRight: QueryNode, ownedTarget: QueryNode, ghost ownedShape: QueryShape)
    requires ownedTree.root == ownedRoot
    requires ownedRoot.right == ownedRight && ownedRight.left == ownedTarget
    requires ownedRoot in ShapeNodes(ownedShape) && ownedRight in ShapeNodes(ownedShape)
    requires ownedRoot != ownedTarget && ownedRight != ownedTarget
    requires ShapeRoot(ownedShape) == ownedRoot
    requires ShapeValid(ownedShape) && ShapeOwned(ownedShape) && ShapeOrdered(ownedShape)
    requires ownedTarget in ShapeNodes(ownedShape) && ownedTarget.key == 15
    requires exists n: QueryNode :: n in ShapeNodes(ownedShape) && n.key == 15
    requires forall n: QueryNode :: n in ShapeNodes(ownedShape) && n.key == 15 ==>
      n == ownedTarget
    requires ownedTarget.count == 1
    requires forall n: QueryNode :: n in ShapeNodes(ownedShape) ==>
      allocated(n) && n.count > 0 && n.BucketValid()
    requires ShapePathNodes(ownedShape, 15) <= ShapeNodes(ownedShape)
    requires ShapePathArrays(ownedShape, 15) <= ShapeArrays(ownedShape)
    modifies ownedTree, ShapeNodes(ownedShape), ShapeArrays(ownedShape)
  {
    ghost var oldTargetItems := ownedTarget.items[..ownedTarget.count];
    ghost var oldTargetArray := ownedTarget.items;
    ghost var oldTargetCapacity := ownedTarget.items.Length;
    ghost var oldTargetCount := ownedTarget.count;
    ghost var oldRootItems := ownedRoot.items[..ownedRoot.count];
    ghost var oldRightItems := ownedRight.items[..ownedRight.count];
    ghost var oldRootAdd := ownedRoot.add;
    ghost var oldRightAdd := ownedRight.add;
    ghost var oldTargetAdd := ownedTarget.add;
    ghost var oldTargetLocalAdd := ownedTarget.localAdd;
    var insertedTarget, insertedIndex, insertedAccumulated := ownedTree.AddExistingKey(
      15, 9, 30, 40, ownedShape);
    assert ownedTree.root == ownedRoot && ownedRoot.right == ownedRight &&
      ownedRight.left == ownedTarget;
    assert insertedTarget == ownedTarget;
    assert insertedIndex == 1;
    assert ownedTarget.count == 2 && ownedTarget.items[insertedIndex].id == 9 &&
      ownedTarget.items[insertedIndex].maxCap == 40;
    assert ownedTarget.items[insertedIndex].baseScore + ownedTarget.localAdd +
      ownedTarget.add + insertedAccumulated == 30;
    assert ownedTarget.items[..insertedIndex] == oldTargetItems;
    if oldTargetCount == oldTargetCapacity {
      assert fresh(ownedTarget.items);
    } else {
      assert ownedTarget.items == oldTargetArray;
    }
    assert ownedRoot.items[..ownedRoot.count] == oldRootItems;
    assert ownedRight.items[..ownedRight.count] == oldRightItems;
    assert ownedRoot.add == oldRootAdd && ownedRight.add == oldRightAdd &&
      ownedTarget.add == oldTargetAdd && ownedTarget.localAdd == oldTargetLocalAdd;
    assert ShapeValid(ownedShape) && ShapeOwned(ownedShape) &&
      ShapeOrdered(ownedShape);
    assert forall n: QueryNode :: n in ShapeNodes(ownedShape) ==> n.BucketValid();
  }

  method VerifyOwnedLeftLeafShapeUpdate(tree: QueriesTreap,
      root: QueryNode, ghost shape: QueryShape)
    requires ShapeRoot(shape) == root && ShapeValid(shape)
    requires ShapeOrdered(shape)
    requires ShapeValid(shape.right)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.count > 0 && n.BucketValid() && allocated(n)
    requires root.key == 10
    requires root.left == null && root.right != root
    requires root.BucketValid() && root.CacheValid() && root.count > 0
    requires forall n: QueryNode :: n in ShapeNodes(shape.right) ==> allocated(n)
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies root
  {
    var inserted, resultShape := tree.AddNewLeftLeafOwned(
      root, 5, 20, 30, 18, 0, shape);
    assert inserted.key == 5 && inserted.items[0].id == 20;
    assert inserted.items[0].baseScore + root.add == 30;
    assert resultShape == QueryBranch(root,
      QueryBranch(inserted, QueryEmpty, QueryEmpty), shape.right);
    assert root.left == inserted && root.right == ShapeRoot(shape.right);
    assert root.BucketValid() && root.CacheValid();
    assert inserted.BucketValid() && inserted.CacheValid();
  }

  method VerifyOwnedTwoLevelNoRotationInsertion()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 30, 8, 24);
    var child := new QueryNode(20, 31, 12, 16);
    root.right := child;
    root.add := 3;
    child.add := 4;
    tree.Pull(child);
    tree.Pull(root);
    tree.root := root;
    ghost var shape := QueryBranch(root, QueryEmpty,
      QueryBranch(child, QueryEmpty, QueryEmpty));
    var inserted, resultShape, pathOffset :=
      tree.AddNewKeyRightLeftOwned(root, 15, 32, 30, 18, shape);
    assert inserted.key == 15 && inserted.items[0].id == 32;
    assert pathOffset == root.add + child.add;
    assert inserted.items[0].baseScore + pathOffset == 30;
    assert child.left == inserted && root.right == child;
    assert resultShape == QueryBranch(root, QueryEmpty,
      QueryBranch(child, QueryBranch(inserted, QueryEmpty, QueryEmpty), QueryEmpty));
    assert inserted.BucketValid() && inserted.CacheValid();
    assert child.BucketValid() && child.CacheValid();
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyOwnedRightLeafShapeUpdate()
  {
    var tree := new QueriesTreap(0);
    var root := new QueryNode(10, 40, 8, 24);
    var left := new QueryNode(5, 41, 12, 16);
    root.left := left;
    root.add := 3;
    tree.Pull(root);
    tree.root := root;
    ghost var shape := QueryBranch(root,
      QueryBranch(left, QueryEmpty, QueryEmpty), QueryEmpty);
    var inserted, resultShape :=
      tree.AddNewRightLeafOwned(root, 15, 42, 30, 18, 0, shape);
    assert inserted.key == 15 && inserted.items[0].id == 42;
    assert inserted.items[0].baseScore + root.add == 30;
    assert resultShape == QueryBranch(root,
      QueryBranch(left, QueryEmpty, QueryEmpty),
      QueryBranch(inserted, QueryEmpty, QueryEmpty));
    assert root.right == inserted && root.left == left;
    assert inserted.BucketValid() && inserted.CacheValid();
    assert root.BucketValid() && root.CacheValid();
  }

  method VerifyOwnedRecursiveNewKeyNoRotation(tree: QueriesTreap,
      root: QueryNode, right: QueryNode, target: QueryNode,
      ghost shape: QueryShape)
    requires tree.root == root && ShapeRoot(shape) == root
    requires root.right == right && right.right == target
    requires root.key == 10 && right.key == 20 && target.key == 30
    requires root.add == 3 && right.add == 4 && target.add == 5
    requires root.BucketValid() && right.BucketValid() && target.BucketValid()
    requires root.CacheValid() && right.CacheValid() && target.CacheValid()
    requires root.priority == 2100000000 && right.priority == 1900000000 &&
      target.priority == 1700000000
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
    requires ShapeOwned(shape)
    requires shape == QueryBranch(root, QueryEmpty,
      QueryBranch(right, QueryEmpty, QueryBranch(target, QueryEmpty, QueryEmpty)))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.count > 0 && allocated(n) && n.key != 25
    requires ShapePathPriorityAtLeast(shape, 25,
      ((25 + 1) * 1103515245 + 12345) % 2147483647)
    requires ShapePathNodes(shape, 25) <= {root, right, target}
    modifies tree, root, right, target, ShapeArrays(shape)
  {
    var resultRoot, inserted, oldCount, scoreOffset, resultShape :=
      tree.AddAtOwned(root, 25, 53, 100, 18, 0, shape);
    assert resultRoot == root;
    assert tree.root == root;
    assert inserted.key == 25 && inserted.items[0].id == 53;
    assert oldCount == 0;
    assert inserted.items[0].baseScore + inserted.localAdd +
      inserted.add + scoreOffset == 100;
    reveal ShapeInsertAt();
    assert ShapeInsertAt(shape, 25, inserted) ==
      QueryBranch(root, QueryEmpty, ShapeInsertAt(shape.right, 25, inserted));
    assert ShapeInsertAt(shape.right, 25, inserted) ==
      QueryBranch(right, QueryEmpty, ShapeInsertAt(shape.right.right, 25, inserted));
    assert ShapeInsertAt(shape.right.right, 25, inserted) ==
      QueryBranch(target, ShapeInsertAt(shape.right.right.left, 25, inserted), QueryEmpty);
    assert ShapeInsertAt(shape.right.right.left, 25, inserted) ==
      QueryBranch(inserted, QueryEmpty, QueryEmpty);
    assert resultShape == QueryBranch(root, QueryEmpty,
      QueryBranch(right, QueryEmpty,
        QueryBranch(target, QueryBranch(inserted, QueryEmpty, QueryEmpty), QueryEmpty)));
    assert ShapeValid(resultShape) && ShapeOrdered(resultShape);
    reveal ShapeValid();
    assert ShapeValid(resultShape.right);
    reveal ShapeValid();
    assert ShapeValid(resultShape.right.right);
    reveal ShapeValid();
    ShapeNodeCacheValid(resultShape, inserted);
    assert target.left == inserted && right.right == target && root.right == right;
    assert root.CacheValid() && right.CacheValid() && target.CacheValid();
    assert inserted.BucketValid() && inserted.CacheValid();
  }

  method VerifyOwnedSingletonLeafRotation(
      tree: QueriesTreap, root: QueryNode, ghost shape: QueryShape)
    requires tree.root == root && ShapeRoot(shape) == root
    requires root.key == 0 && root.left == null && root.right == null
    requires root.priority == ((root.key + 1) * 1103515245 + 12345) % 2147483647
    requires root.count > 0 && root.BucketValid() && root.CacheValid()
    requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires shape == QueryBranch(root, QueryEmpty, QueryEmpty)
    requires ((2 + 1) * 1103515245 + 12345) % 2147483647 > root.priority
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    modifies tree, root, ShapeArrays(shape)
  {
    var resultRoot, inserted, oldCount, scoreOffset, resultShape :=
      tree.AddAtOwned(root, 2, 61, 30, 18, 0, shape);
    assert oldCount == 0;
    assert resultRoot == inserted;
    assert inserted.key == 2 && inserted.items[0].id == 61;
    assert inserted.items[0].baseScore + inserted.localAdd +
      inserted.add + scoreOffset == 30;
    assert inserted.priority > root.priority;
    assert resultShape == QueryBranch(inserted,
      QueryBranch(root, QueryEmpty, QueryEmpty), QueryEmpty);
    assert inserted.left == root && inserted.right == null;
    assert root.left == null && root.right == null;
    assert ShapeValid(resultShape) && ShapeOrdered(resultShape);
    ShapeNodeCacheValid(resultShape, inserted);
  }

  method VerifyOwnedRightChildLeafRotation(
      tree: QueriesTreap, root: QueryNode, child: QueryNode,
      ghost shape: QueryShape)
    requires tree.root == root && ShapeRoot(shape) == root
    requires root.key == 0 && child.key == 3
    requires root.right == child && root.left == null
    requires child.left == null && child.right == null
    requires root.priority == ((root.key + 1) * 1103515245 + 12345) % 2147483647
    requires child.priority == ((child.key + 1) * 1103515245 + 12345) % 2147483647
    requires root.add == 0
    requires root.BucketValid() && child.BucketValid()
    requires root.CacheValid() && child.CacheValid()
    requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires shape == QueryBranch(root, QueryEmpty,
      QueryBranch(child, QueryEmpty, QueryEmpty))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 > child.priority
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies tree, root, child, ShapeArrays(shape)
  {
    assert shape.right.QueryBranch? && shape.right.left.QueryEmpty? &&
      shape.right.right.QueryEmpty?;
    assert 5 > shape.right.node.key;
    assert ((5 + 1) * 1103515245 + 12345) % 2147483647 >
      shape.right.node.priority;
    assert ((5 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority;
    var resultRoot, inserted, oldCount, targetAccumulated, resultShape :=
      tree.AddAtOwned(root, 5, 62, 30, 18, 0, shape);
    assert resultRoot == root;
    assert oldCount == 0;
    assert targetAccumulated == 0;
    assert inserted.key == 5 && inserted.items[0].id == 62;
    assert inserted.items[0].baseScore + inserted.localAdd +
      inserted.add + targetAccumulated == 30;
    assert inserted.priority > child.priority;
    assert inserted.left == child && inserted.right == null;
    assert root.right == inserted && child.left == null && child.right == null;
    assert resultShape == QueryBranch(root, QueryEmpty,
      QueryBranch(inserted, QueryBranch(child, QueryEmpty, QueryEmpty), QueryEmpty));
    assert ShapeValid(resultShape) && ShapeOrdered(resultShape);
    assert inserted.BucketValid() && inserted.CacheValid();
    assert root.BucketValid() && root.CacheValid();
    assert child.BucketValid() && child.CacheValid();
  }

  method VerifyOwnedLeftChildLeafRotation(
      tree: QueriesTreap, root: QueryNode, child: QueryNode,
      ghost shape: QueryShape)
    requires tree.root == root && ShapeRoot(shape) == root
    requires root.key == 10 && child.key == 3
    requires root.left == child && root.right == null
    requires child.left == null && child.right == null
    requires root.priority == ((root.key + 1) * 1103515245 + 12345) % 2147483647
    requires child.priority == ((child.key + 1) * 1103515245 + 12345) % 2147483647
    requires root.add == 0
    requires root.BucketValid() && child.BucketValid()
    requires root.CacheValid() && child.CacheValid()
    requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires shape == QueryBranch(root,
      QueryBranch(child, QueryEmpty, QueryEmpty), QueryEmpty)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> allocated(n)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.count > 0
    requires ((2 + 1) * 1103515245 + 12345) % 2147483647 > child.priority
    requires ((2 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies tree, root, child, ShapeArrays(shape)
  {
    var resultRoot, inserted, oldCount, targetAccumulated, resultShape :=
      tree.AddAtOwned(root, 2, 63, 30, 18, 0, shape);
    assert resultRoot == root && oldCount == 0 && targetAccumulated == 0;
    assert inserted.key == 2 && inserted.items[0].id == 63;
    assert inserted.items[0].baseScore + inserted.localAdd +
      inserted.add + targetAccumulated == 30;
    assert inserted.priority > child.priority;
    assert inserted.left == null && inserted.right == child;
    assert root.left == inserted && child.left == null && child.right == null;
    assert resultShape == QueryBranch(root,
      QueryBranch(inserted, QueryEmpty,
        QueryBranch(child, QueryEmpty, QueryEmpty)), QueryEmpty);
    assert ShapeValid(resultShape) && ShapeOrdered(resultShape);
    assert inserted.BucketValid() && inserted.CacheValid();
    assert root.BucketValid() && root.CacheValid();
    assert child.BucketValid() && child.CacheValid();
  }

  method VerifyOwnedRightRightGrandchildLeafRotation(
      tree: QueriesTreap, root: QueryNode, middle: QueryNode, leaf: QueryNode,
      ghost shape: QueryShape)
    requires tree.root == root && ShapeRoot(shape) == root
    requires root.key == 0 && middle.key == 3 && leaf.key == 4
    requires root.left == null && root.right == middle
    requires middle.left == null && middle.right == leaf
    requires leaf.left == null && leaf.right == null
    requires root.priority == 2000000000 && middle.priority == 1000000000 &&
      leaf.priority == 0
    requires root.add == 3 && middle.add == 4 && leaf.add == 5
    requires root.BucketValid() && middle.BucketValid() && leaf.BucketValid()
    requires root.CacheValid() && middle.CacheValid() && leaf.CacheValid()
    requires ShapeValid(shape) && ShapeOwned(shape) && ShapeOrdered(shape)
    requires ShapeBucketsValid(shape)
    requires shape == QueryBranch(root, QueryEmpty,
      QueryBranch(middle, QueryEmpty,
        QueryBranch(leaf, QueryEmpty, QueryEmpty)))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.count > 0 && allocated(n)
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 > leaf.priority
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 <= middle.priority
    requires ((5 + 1) * 1103515245 + 12345) % 2147483647 <= root.priority
    modifies tree, root, middle, leaf, ShapeArrays(shape)
  {
    var resultRoot, inserted, oldCount, targetAccumulated, resultShape :=
      tree.AddAtOwned(root, 5, 69, 100, 18, 0, shape);
    assert resultRoot == root && oldCount == 0;
    assert inserted.key == 5 && inserted.items[0].id == 69;
    assert inserted.items[0].baseScore + inserted.localAdd +
      inserted.add + targetAccumulated == 100;
    assert ShapeValid(resultShape) && ShapeOrdered(resultShape);
  }

  method {:isolate_assertions} VerifyAddAtSupportedCases()
  {
    var emptyTree := new QueriesTreap(0);
    var emptyResult := emptyTree.AddAt(null, 8, 72, 90, 16, 3);
    assert emptyResult.key == 8 && emptyResult.count == 1;
    assert emptyResult.items[0].id == 72 && emptyResult.items[0].baseScore + 3 == 90;
    assert emptyResult.BucketValid() && emptyResult.CacheValid();

    var leafTree := new QueriesTreap(0);
    var leaf := new QueryNode(10, 70, 8, 24);
    leaf.priority := 2147483646;
    leaf.add := 7;
    leafTree.Pull(leaf);
    var leafResult := leafTree.AddAt(leaf, 5, 71, 100, 18, 0);
    assert leafResult == leaf && leaf.left != null && leaf.left.key == 5;
    assert leaf.left.items[0].id == 71 && leaf.left.items[0].baseScore + leaf.add == 100;
    assert leaf.BucketValid() && leaf.CacheValid();

    var rotationTree := new QueriesTreap(0);
    var rotationLeaf := new QueryNode(10, 73, 8, 24);
    rotationLeaf.priority := 0;
    rotationTree.Pull(rotationLeaf);
    var rotationResult := rotationTree.AddAt(rotationLeaf, 5, 74, 60, 12, 0);
    assert rotationResult.key == 5 && rotationResult.priority > rotationLeaf.priority;
    assert rotationResult.right == rotationLeaf && rotationLeaf.left == null;
    assert rotationResult.BucketValid() && rotationResult.CacheValid();
    assert rotationLeaf.BucketValid() && rotationLeaf.CacheValid();

    var sameTree := new QueriesTreap(0);
    var sameRoot := new QueryNode(3, 75, 4, 8);
    sameTree.Pull(sameRoot);
    var sameResult := sameTree.AddAt(sameRoot, 3, 76, 11, 9, 0);
    assert sameResult == sameRoot && sameRoot.count == 2;
    assert sameRoot.items[1].id == 76 && sameRoot.BucketValid() && sameRoot.CacheValid();
  }

  method {:verify false} Main() {
    VerifyPersistentWitness();
    VerifyCollectionResults();
    var ownedSmoke := new OwnedQueriesTreap(0);
    var ownedFirst := ownedSmoke.Add(10, 1, 5, 30);
    var ownedSecond := ownedSmoke.Add(20, 2, 8, 30);
    var ownedIds := ownedSmoke.tree.CollectForValue(25, 5);
    expect ownedIds == [2];
    ownedSmoke.RangeAddKeysGreaterThan(10, -3);
    ownedIds := ownedSmoke.tree.CollectForValue(25, 5);
    expect ownedIds == [];
    ownedIds := ownedSmoke.tree.CollectForValue(25, 4);
    expect ownedIds == [1, 2];
    ownedSmoke.Remove(10, 99);
    expect ownedFirst.count == 1;
    ownedSmoke.Remove(10, 1);
    ownedIds := ownedSmoke.tree.CollectForValue(25, 0);
    expect ownedIds == [2] && ownedSecond.count == 1;
    ownedSmoke.Remove(20, 2);
    expect ownedSmoke.tree.root == null;
    VerifySameKeyInsertion();
    VerifyGeneralOwnedInsertion();
    VerifyMergeGraft(true);
    VerifyMergeGraft(false);
    CheckSplitRuntime(0);
    CheckSplitRuntime(7);
    CheckSplitRuntime(10);
    CheckSplitRuntime(20);
    var generalAddAtTree := new QueriesTreap(0);
    var generalRoot := new QueryNode(10, 201, 4, 20);
    var generalChild := new QueryNode(5, 202, 9, 20);
    generalRoot.priority, generalChild.priority := 1, 0;
    generalRoot.add, generalChild.add := 3, -4;
    generalRoot.left := generalChild;
    generalAddAtTree.Pull(generalChild);
    generalAddAtTree.Pull(generalRoot);
    ghost var generalShape := QueryBranch(generalRoot,
      QueryBranch(generalChild, QueryEmpty, QueryEmpty), QueryEmpty);
    generalAddAtTree.root := generalAddAtTree.AddAt(
      generalRoot, 3, 203, 30, 20, 7, generalShape);
    var generalOffset := generalAddAtTree.AccumulatedAddAtKey(3);
    expect generalAddAtTree.root.key == 3;
    expect generalAddAtTree.root.items[0].baseScore + generalOffset + 7 == 30;
    var pendingTree := new QueriesTreap(0);
    var pendingRoot := new QueryNode(10, 100, 4, 20);
    var pendingLeft := new QueryNode(5, 101, 9, 20);
    var pendingRight := new QueryNode(20, 102, -2, 20);
    pendingRoot.left, pendingRoot.right := pendingLeft, pendingRight;
    pendingRoot.priority, pendingLeft.priority, pendingRight.priority := 1, 2, 0;
    pendingRoot.add, pendingRoot.localAdd := 3, -1;
    pendingLeft.add, pendingLeft.localAdd := -4, 1;
    pendingRight.add, pendingRight.localAdd := 6, -2;
    pendingTree.Pull(pendingLeft);
    pendingTree.Pull(pendingRight);
    pendingTree.Pull(pendingRoot);
    pendingTree.root := pendingRoot;
    ghost var pendingShape := QueryBranch(pendingRoot,
      QueryBranch(pendingLeft, QueryEmpty, QueryEmpty),
      QueryBranch(pendingRight, QueryEmpty, QueryEmpty));
    pendingTree.Add(3, 103, 30, 20, pendingShape);
    var pendingTarget := pendingTree.root;
    expect pendingTree.root == pendingTarget && pendingTarget.key == 3;
    var pendingRootOffset := pendingTree.AccumulatedAddAtKey(10);
    var pendingLeftOffset := pendingTree.AccumulatedAddAtKey(5);
    var pendingRightOffset := pendingTree.AccumulatedAddAtKey(20);
    var pendingTargetOffset := pendingTree.AccumulatedAddAtKey(3);
    expect pendingRoot.items[0].baseScore + pendingRootOffset == 6;
    expect pendingLeft.items[0].baseScore + pendingLeftOffset == 9;
    expect pendingRight.items[0].baseScore + pendingRightOffset == 5;
    expect pendingTarget.items[0].baseScore + pendingTargetOffset == 30;
    VerifyNewLeftInsertionWithoutRotation();
    VerifyNewRightInsertionWithoutRotation();
    VerifyTwoLevelNoRotationInsertion();
    VerifyOwnedTwoLevelNoRotationInsertion();
    VerifyOwnedRightLeafShapeUpdate();
    VerifyAddAtSupportedCases();
    var ownedRotationLeafTree := new QueriesTreap(0);
    var ownedRotationLeaf := new QueryNode(0, 60, 10, 20);
    ownedRotationLeafTree.root := ownedRotationLeaf;
    ghost var ownedRotationLeafShape :=
      QueryBranch(ownedRotationLeaf, QueryEmpty, QueryEmpty);
    VerifyOwnedSingletonLeafRotation(
      ownedRotationLeafTree, ownedRotationLeaf, ownedRotationLeafShape);
    var ownedRightRotationTree := new QueriesTreap(0);
    var ownedRightRotationRoot := new QueryNode(0, 64, 10, 20);
    var ownedRightRotationChild := new QueryNode(3, 65, 12, 16);
    ownedRightRotationRoot.right := ownedRightRotationChild;
    ownedRightRotationTree.Pull(ownedRightRotationRoot);
    ownedRightRotationTree.root := ownedRightRotationRoot;
    ghost var ownedRightRotationShape := QueryBranch(ownedRightRotationRoot,
      QueryEmpty, QueryBranch(ownedRightRotationChild, QueryEmpty, QueryEmpty));
    VerifyOwnedRightChildLeafRotation(ownedRightRotationTree,
      ownedRightRotationRoot, ownedRightRotationChild, ownedRightRotationShape);
    var ownedLeftRotationTree := new QueriesTreap(0);
    var ownedLeftRotationRoot := new QueryNode(10, 66, 10, 20);
    var ownedLeftRotationChild := new QueryNode(3, 67, 12, 16);
    ownedLeftRotationRoot.left := ownedLeftRotationChild;
    ownedLeftRotationTree.Pull(ownedLeftRotationRoot);
    ownedLeftRotationTree.root := ownedLeftRotationRoot;
    ghost var ownedLeftRotationShape := QueryBranch(ownedLeftRotationRoot,
      QueryBranch(ownedLeftRotationChild, QueryEmpty, QueryEmpty), QueryEmpty);
    VerifyOwnedLeftChildLeafRotation(ownedLeftRotationTree,
      ownedLeftRotationRoot, ownedLeftRotationChild, ownedLeftRotationShape);
    var ownedGrandchildRotationTree := new QueriesTreap(0);
    var ownedGrandchildRotationRoot := new QueryNode(0, 66, 10, 20);
    var ownedGrandchildRotationMiddle := new QueryNode(3, 67, 12, 16);
    var ownedGrandchildRotationLeaf := new QueryNode(4, 68, 8, 24);
    ownedGrandchildRotationRoot.priority := 2000000000;
    ownedGrandchildRotationMiddle.priority := 1000000000;
    ownedGrandchildRotationLeaf.priority := 0;
    ownedGrandchildRotationRoot.add := 3;
    ownedGrandchildRotationMiddle.add := 4;
    ownedGrandchildRotationLeaf.add := 5;
    ownedGrandchildRotationMiddle.right := ownedGrandchildRotationLeaf;
    ownedGrandchildRotationRoot.right := ownedGrandchildRotationMiddle;
    ownedGrandchildRotationTree.Pull(ownedGrandchildRotationLeaf);
    ownedGrandchildRotationTree.Pull(ownedGrandchildRotationMiddle);
    ownedGrandchildRotationTree.Pull(ownedGrandchildRotationRoot);
    ownedGrandchildRotationTree.root := ownedGrandchildRotationRoot;
    ghost var ownedGrandchildRotationShape := QueryBranch(
      ownedGrandchildRotationRoot, QueryEmpty,
      QueryBranch(ownedGrandchildRotationMiddle, QueryEmpty,
        QueryBranch(ownedGrandchildRotationLeaf, QueryEmpty, QueryEmpty)));
    VerifyOwnedRightRightGrandchildLeafRotation(ownedGrandchildRotationTree,
      ownedGrandchildRotationRoot, ownedGrandchildRotationMiddle,
      ownedGrandchildRotationLeaf, ownedGrandchildRotationShape);
    var addAtLeafTree := new QueriesTreap(0);
    var addAtLeafRoot := new QueryNode(10, 70, 8, 24);
    addAtLeafRoot.priority := 2147483646;
    addAtLeafRoot.add := 7;
    addAtLeafTree.Pull(addAtLeafRoot);
    addAtLeafTree.root := addAtLeafRoot;
    var addAtLeafResult := addAtLeafTree.AddAt(
      addAtLeafRoot, 5, 71, 100, 18, 0);
    assert addAtLeafResult == addAtLeafRoot && addAtLeafRoot.left != null;
    assert addAtLeafRoot.left.key == 5 && addAtLeafRoot.left.items[0].id == 71;
    assert addAtLeafRoot.left.items[0].baseScore + addAtLeafRoot.add == 100;
    assert addAtLeafRoot.BucketValid() && addAtLeafRoot.CacheValid();
    var addAtEmptyResult := addAtLeafTree.AddAt(
      null, 8, 72, 90, 16, 3);
    assert addAtEmptyResult.key == 8 && addAtEmptyResult.items[0].id == 72;
    assert addAtEmptyResult.items[0].baseScore + 3 == 90;
    var ownedRecursiveTree := new QueriesTreap(0);
    var recursiveRoot := new QueryNode(10, 50, 20, 30);
    var recursiveRight := new QueryNode(20, 51, 15, 25);
    var recursiveTarget := new QueryNode(30, 52, 10, 20);
    recursiveRoot.right := recursiveRight;
    recursiveRight.right := recursiveTarget;
    recursiveRoot.priority := 2100000000;
    recursiveRight.priority := 1900000000;
    recursiveTarget.priority := 1700000000;
    recursiveRoot.add := 3;
    recursiveRight.add := 4;
    recursiveTarget.add := 5;
    ownedRecursiveTree.Pull(recursiveRight);
    ownedRecursiveTree.Pull(recursiveRoot);
    ownedRecursiveTree.root := recursiveRoot;
    ghost var recursiveShape := QueryBranch(recursiveRoot, QueryEmpty,
      QueryBranch(recursiveRight, QueryEmpty,
        QueryBranch(recursiveTarget, QueryEmpty, QueryEmpty)));
    VerifyOwnedRecursiveNewKeyNoRotation(ownedRecursiveTree,
      recursiveRoot, recursiveRight, recursiveTarget, recursiveShape);
    var ownedTree := new QueriesTreap(0);
    var ownedRoot := new QueryNode(10, 1, 4, 30);
    var ownedRight := new QueryNode(20, 3, 10, 25);
    var ownedTarget := new QueryNode(15, 4, 12, 35);
    ownedRoot.right := ownedRight;
    ownedRight.left := ownedTarget;
    ownedRoot.add := 3;
    ownedRight.add := 4;
    ownedTarget.localAdd := -2;
    ownedTree.Pull(ownedTarget);
    ownedTree.Pull(ownedRight);
    ownedTree.Pull(ownedRoot);
    ownedTree.root := ownedRoot;
    ghost var ownedShape := QueryBranch(ownedRoot,
      QueryEmpty,
      QueryBranch(ownedRight,
        QueryBranch(ownedTarget, QueryEmpty, QueryEmpty),
        QueryEmpty));
    VerifyOwnedRecursiveInsertion(ownedTree, ownedRoot, ownedRight, ownedTarget, ownedShape);
    var leafShapeTree := new QueriesTreap(0);
    var leafShapeRoot := new QueryNode(10, 30, 8, 24);
    var leafShapeRight := new QueryNode(20, 31, 12, 16);
    leafShapeRoot.right := leafShapeRight;
    leafShapeTree.Pull(leafShapeRoot);
    leafShapeTree.root := leafShapeRoot;
    ghost var leafShape := QueryBranch(leafShapeRoot, QueryEmpty,
      QueryBranch(leafShapeRight, QueryEmpty, QueryEmpty));
    VerifyOwnedLeftLeafShapeUpdate(leafShapeTree, leafShapeRoot, leafShape);
    var publicAdd := new QueriesTreap(0);
    VerifyPublicAddEmpty(publicAdd);
    var leafRoot := new QueryNode(3, 10, 4, 8);
    var leafTree := new QueriesTreap(0);
    leafTree.root := leafRoot;
    VerifyPublicAddLeaf(leafTree, leafRoot);
    var sameKeyRoot := new QueryNode(3, 10, 4, 8);
    var sameKeyTree := new QueriesTreap(0);
    sameKeyTree.root := sameKeyRoot;
    VerifyPublicAddSameKeyLeaf(sameKeyTree, sameKeyRoot);
    var branchRoot := new QueryNode(3, 10, 4, 8);
    var branchChild := new QueryNode(1, 13, 9, 7);
    branchRoot.left := branchChild;
    branchRoot.add := -3;
    var branchTree := new QueriesTreap(0);
    branchTree.root := branchRoot;
    branchTree.Pull(branchRoot);
    VerifyPublicAddSameKeyBranch(branchTree, branchRoot, branchChild);
    var missingTree := new QueriesTreap(0);
    var missingRoot := new QueryNode(3, 10, 4, 8);
    var existingRight := new QueryNode(4, 11, 9, 12);
    missingRoot.right := existingRight;
    missingRoot.add := -3;
    missingTree.Pull(missingRoot);
    missingTree.root := missingRoot;
    VerifyPublicAddMissingChild(missingTree, missingRoot, 1);
    expect missingRoot.right == existingRight && missingRoot.left.key == 1;
    expect missingRoot.left.items[0].baseScore + missingRoot.add == 30;
    var missingRightTree := new QueriesTreap(0);
    var missingRightRoot := new QueryNode(0, 10, 4, 8);
    var existingLeft := new QueryNode(-1, 11, 9, 12);
    missingRightRoot.left := existingLeft;
    missingRightRoot.add := 5;
    missingRightTree.Pull(missingRightRoot);
    missingRightTree.root := missingRightRoot;
    VerifyPublicAddMissingChild(missingRightTree, missingRightRoot, 1);
    expect missingRightRoot.left == existingLeft && missingRightRoot.right.key == 1;
    expect missingRightRoot.right.items[0].baseScore + missingRightRoot.add == 30;
    VerifyRotationWithStaleCaches();
    var recursiveTree := new QueriesTreap(0);
    recursiveTree.Add(3, 10, 4, 8);
    recursiveTree.Add(1, 11, 30, 15);
    recursiveTree.Add(0, 12, 6, 20);
    expect recursiveTree.root.key == 0;
    var recursiveIds := recursiveTree.CollectForValue(3, 0);
    expect recursiveIds == [12, 11, 10];
    var rotateRightTree := new QueriesTreap(0);
    var rotateRightRoot := new QueryNode(1, 21, 4, 8);
    rotateRightRoot.add := 5;
    rotateRightRoot.localAdd := -2;
    rotateRightTree.Pull(rotateRightRoot);
    rotateRightTree.root := rotateRightRoot;
    VerifyPublicAddLeafRotation(rotateRightTree, rotateRightRoot, 0);
    expect rotateRightTree.root.key == 0 && rotateRightTree.root.right == rotateRightRoot;
    expect rotateRightRoot.items[0].baseScore + rotateRightRoot.localAdd + rotateRightRoot.add == 7;
    expect rotateRightTree.root.items[0].baseScore + rotateRightTree.root.localAdd + rotateRightTree.root.add == 30;
    var rotateLeftTree := new QueriesTreap(0);
    var rotateLeftRoot := new QueryNode(1, 22, 4, 8);
    rotateLeftRoot.add := -5;
    rotateLeftRoot.localAdd := 2;
    rotateLeftTree.Pull(rotateLeftRoot);
    rotateLeftTree.root := rotateLeftRoot;
    VerifyPublicAddLeafRotation(rotateLeftTree, rotateLeftRoot, 2);
    expect rotateLeftTree.root.key == 2 && rotateLeftTree.root.left == rotateLeftRoot;
    expect rotateLeftRoot.items[0].baseScore + rotateLeftRoot.localAdd + rotateLeftRoot.add == 1;
    expect rotateLeftTree.root.items[0].baseScore + rotateLeftTree.root.localAdd + rotateLeftTree.root.add == 30;
    var delegated := new QueriesTreap(0);
    delegated.Add(3, 10, 4, 8);
    delegated.Add(1, 11, 30, 15);
    var delegatedIds := delegated.CollectForValue(1, 0);
    expect delegatedIds == [11];
    var rotations := new QueriesTreap(0);
    var leftRoot := new QueryNode(10, 20, 4, 8);
    var leftPivot := new QueryNode(20, 21, 9, 12);
    var leftMiddle := new QueryNode(15, 22, 6, 10);
    leftRoot.right := leftPivot;
    leftPivot.left := leftMiddle;
    leftRoot.priority := 1;
    leftPivot.priority := 2;
    rotations.Pull(leftMiddle);
    rotations.Pull(leftPivot);
    rotations.Pull(leftRoot);
    rotations.Push(leftRoot);
    rotations.Push(leftPivot);
    var leftResult := rotations.RotateLeft(leftRoot);
    expect leftResult == leftPivot;
    expect leftResult.left == leftRoot && leftRoot.right == leftMiddle;
    var rightRoot := new QueryNode(20, 30, 4, 8);
    var rightPivot := new QueryNode(10, 31, 9, 12);
    var rightMiddle := new QueryNode(15, 32, 6, 10);
    rightRoot.left := rightPivot;
    rightPivot.right := rightMiddle;
    rightRoot.priority := 1;
    rightPivot.priority := 2;
    rotations.Pull(rightMiddle);
    rotations.Pull(rightPivot);
    rotations.Pull(rightRoot);
    rotations.Push(rightRoot);
    rotations.Push(rightPivot);
    var rightResult := rotations.RotateRight(rightRoot);
    expect rightResult == rightPivot;
    expect rightResult.right == rightRoot && rightRoot.left == rightMiddle;
    var bucket := new QueryNode(10, 1, -3, 5);
    bucket.Insert(2, 8, 1);
    bucket.Insert(1, 4, 20);
    bucket.Insert(3, 7, 9);
    bucket.Insert(4, -10, 6);
    expect bucket.count == 5 && bucket.items.Length > 4;
    expect bucket.localMax == 8 && bucket.localCap == 20;
    bucket.Delete(99);
    bucket.Delete(1);
    expect bucket.count == 4 && bucket.items[1].id == 1;
    bucket.Delete(2);
    expect bucket.localMax == 7 && bucket.localCap == 20;
    bucket.Delete(1);
    expect bucket.localMax == 7 && bucket.localCap == 9;
    bucket.Delete(3);
    bucket.Delete(4);
    bucket.Delete(4);
    expect bucket.count == 0;
    var tree := new QueriesTreap(8);
    tree.Add(10, 1, 5, 20);
    tree.Add(20, 2, 8, 30);
    tree.Add(10, 3, 9, 15);
    var ids := tree.CollectForValue(12, 4);
    expect multiset(ids) == multiset{1, 3};
    tree.RangeAddKeysGreaterThan(10, -5);
    var accumulated := tree.AccumulatedAddAtKey(20);
    expect accumulated == -5;
    ids := tree.CollectForValue(25, 4);
    expect |ids| == 0;
    tree.RangeAddKeysGreaterThan(10, 3);
    accumulated := tree.AccumulatedAddAtKey(20);
    expect accumulated == -2;
    ids := tree.CollectForValue(25, 4);
    expect ids == [2];
    tree.Remove(10, 1);
    ids := tree.CollectForValue(12, 4);
    expect ids == [3];
    var deletionTree := new QueriesTreap(0);
    var deletionRoot := new QueryNode(10, 1, 10, 30);
    var deletionLeft := new QueryNode(5, 2, 10, 30);
    var deletionRight := new QueryNode(20, 3, 10, 30);
    deletionRoot.priority, deletionLeft.priority, deletionRight.priority := 10, 5, 4;
    deletionRoot.left, deletionRoot.right, deletionRoot.add := deletionLeft, deletionRight, 3;
    deletionTree.Pull(deletionRoot);
    deletionTree.root := deletionRoot;
    deletionTree.RangeAddKeysGreaterThan(10, -2);
    ids := deletionTree.CollectForValue(25, 11);
    expect ids == [2, 1];
    deletionTree.Remove(5, 99);
    ids := deletionTree.CollectForValue(25, 0);
    expect ids == [2, 1, 3];
    deletionTree.Remove(10, 1);
    ids := deletionTree.CollectForValue(25, 0);
    expect ids == [2, 3];
    accumulated := deletionTree.AccumulatedAddAtKey(5);
    expect accumulated == 3;
    accumulated := deletionTree.AccumulatedAddAtKey(20);
    expect accumulated == 1;
    deletionTree.Remove(5, 2);
    deletionTree.Remove(20, 3);
    expect deletionTree.root == null;
    var growing := new QueriesTreap(0);
    var index := 0;
    while index < 20 {
      growing.Add(1, index, 10, 20);
      index := index + 1;
    }
    ids := growing.CollectForValue(2, 0);
    expect |ids| == 20;
    index := 0;
    while index < 20 {
      expect ids[index] == index;
      index := index + 1;
    }
    print "queries treap smoke passed\n";
  }
}