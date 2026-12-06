include "QueryNodes.dfy"

module FastQueryShapes {
  import opened FastQueryNodes

  datatype QueryShape = QueryEmpty | QueryBranch(node: QueryNode, left: QueryShape, right: QueryShape)

  ghost function ShapeNodes(shape: QueryShape): set<QueryNode>
    decreases shape
  {
    match shape
    case QueryEmpty => {}
    case QueryBranch(node, left, right) => {node} + ShapeNodes(left) + ShapeNodes(right)
  }

  ghost function ShapeRoot(shape: QueryShape): QueryNode?
  {
    match shape
    case QueryEmpty => null
    case QueryBranch(node, _, _) => node
  }

  ghost predicate AddUsesSpecialCase(node: QueryNode?, key: int)
    reads node
  {
    node == null || key == node.key ||
    (node.left == null && node.right == null) ||
    (((key < node.key && node.left == null) ||
      (key > node.key && node.right == null)) &&
      ((key + 1) * 1103515245 + 12345) % 2147483647 <= node.priority)
  }

  ghost function ShapeInsertAt(shape: QueryShape, key: int,
      inserted: QueryNode): QueryShape
    decreases shape
  {
    match shape
    case QueryEmpty => QueryBranch(inserted, QueryEmpty, QueryEmpty)
    case QueryBranch(node, left, right) =>
      if key < node.key then QueryBranch(node, ShapeInsertAt(left, key, inserted), right)
      else if key > node.key then QueryBranch(node, left, ShapeInsertAt(right, key, inserted))
      else shape
  }

  ghost function ShapeJoin(node: QueryNode, isLeft: bool, shape: QueryShape,
      childShape: QueryShape): QueryShape
    requires shape.QueryBranch?
  {
    if isLeft then QueryBranch(node, childShape, shape.right)
    else QueryBranch(node, shape.left, childShape)
  }

  ghost function ShapeArrays(shape: QueryShape): set<array<QueryEntry?>>
    reads ShapeNodes(shape)
  {
    set node: QueryNode | node in ShapeNodes(shape) :: node.items
  }

  ghost function ShapePathNodes(shape: QueryShape, key: int): set<QueryNode>
    decreases shape
  {
    match shape
    case QueryEmpty => {}
    case QueryBranch(node, left, right) =>
      {node} + (if key < node.key then ShapePathNodes(left, key)
        else if key > node.key then ShapePathNodes(right, key) else {})
  }

  ghost predicate ShapePathPriorityAtLeast(shape: QueryShape, key: int, priority: int)
    reads *
  {
    forall node: QueryNode :: node in ShapePathNodes(shape, key) ==>
      priority <= node.priority
  }

  ghost function ShapePathArrays(shape: QueryShape, key: int): set<array<QueryEntry?>>
    reads ShapePathNodes(shape, key)
  {
    set node: QueryNode | node in ShapePathNodes(shape, key) :: node.items
  }

  lemma ShapePathWithinShape(shape: QueryShape, key: int)
    ensures ShapePathNodes(shape, key) <= ShapeNodes(shape)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      if key < node.key {
        ShapePathWithinShape(left, key);
      } else if key > node.key {
        ShapePathWithinShape(right, key);
      }
  }

  lemma ShapePathLeftSubset(node: QueryNode, left: QueryShape,
        right: QueryShape, key: int)
      requires key < node.key
      ensures ShapePathNodes(left, key) <=
        ShapePathNodes(QueryBranch(node, left, right), key)
  {
      forall child: QueryNode | child in ShapePathNodes(left, key)
        ensures child in ShapePathNodes(QueryBranch(node, left, right), key)
      {
      }
  }

  lemma ShapePathRightSubset(node: QueryNode, left: QueryShape,
        right: QueryShape, key: int)
      requires key > node.key
      ensures ShapePathNodes(right, key) <=
        ShapePathNodes(QueryBranch(node, left, right), key)
  {
      forall child: QueryNode | child in ShapePathNodes(right, key)
        ensures child in ShapePathNodes(QueryBranch(node, left, right), key)
      {
      }
  }

  ghost predicate ShapeOwned(shape: QueryShape)
    reads ShapeNodes(shape)
  {
    forall first, second: QueryNode ::
      first in ShapeNodes(shape) && second in ShapeNodes(shape) && first != second ==>
        first.items != second.items
  }

  lemma ShapeDisjointArraysOwnedTogether(first: QueryShape, second: QueryShape)
    requires ShapeOwned(first) && ShapeOwned(second)
    requires ShapeArrays(first) * ShapeArrays(second) == {}
    ensures forall a: QueryNode, b: QueryNode ::
      (a in ShapeNodes(first) + ShapeNodes(second) &&
       b in ShapeNodes(first) + ShapeNodes(second) && a != b) ==> a.items != b.items
  {
    forall a: QueryNode, b: QueryNode |
        a in ShapeNodes(first) + ShapeNodes(second) &&
        b in ShapeNodes(first) + ShapeNodes(second) && a != b
      ensures a.items != b.items
    {
      if a in ShapeNodes(first) && b in ShapeNodes(second) {
        assert a.items in ShapeArrays(first) && b.items in ShapeArrays(second);
        if a.items == b.items {
          assert a.items in ShapeArrays(first) * ShapeArrays(second);
          assert false;
        }
      } else if a in ShapeNodes(second) && b in ShapeNodes(first) {
        assert a.items in ShapeArrays(second) && b.items in ShapeArrays(first);
        if a.items == b.items {
          assert a.items in ShapeArrays(first) * ShapeArrays(second);
          assert false;
        }
      } else if a in ShapeNodes(first) && b in ShapeNodes(first) {
        assert a.items != b.items;
      } else {
        assert a in ShapeNodes(second) && b in ShapeNodes(second);
        assert a.items != b.items;
      }
    }
  }

  ghost predicate RemovedFrom(before: seq<QueryEntry?>, after: seq<QueryEntry?>, id: int)
    reads *
  {
    ((forall i: nat :: i < |before| ==> before[i] != null && before[i].id != id) &&
      after == before) ||
    (exists i: nat :: i < |before| && before[i] != null && before[i].id == id &&
      (forall j: nat :: j < i ==> before[j] != null && before[j].id != id) &&
      after == before[..i] + before[i + 1..])
  }

  lemma ShapeChildrenArraysDisjoint(shape: QueryShape)
    requires shape.QueryBranch? && ShapeOwned(shape)
    requires ShapeNodes(shape.left) * ShapeNodes(shape.right) == {}
    ensures ShapeArrays(shape.left) * ShapeArrays(shape.right) == {}
  {
    if ShapeArrays(shape.left) * ShapeArrays(shape.right) != {} {
      var items :| items in ShapeArrays(shape.left) && items in ShapeArrays(shape.right);
      var a :| a in ShapeNodes(shape.left) && a.items == items;
      var b :| b in ShapeNodes(shape.right) && b.items == items;
      assert a != b;
      assert a in ShapeNodes(shape) && b in ShapeNodes(shape);
      assert a.items != b.items;
    }
  }

  ghost predicate ShapeLinked(shape: QueryShape)
    reads *
    decreases shape
  {
    match shape
    case QueryEmpty => true
    case QueryBranch(node, left, right) =>
      node.left == ShapeRoot(left) && node.right == ShapeRoot(right) &&
      ShapeLinked(left) && ShapeLinked(right)
  }

  ghost function ShapeAccumulatedAdd(shape: QueryShape, key: int): int
    reads *
    decreases shape
  {
    match shape
    case QueryEmpty => 0
    case QueryBranch(node, left, right) =>
      node.add + (if key == node.key then node.localAdd
        else if key < node.key then ShapeAccumulatedAdd(left, key)
        else ShapeAccumulatedAdd(right, key))
  }

  twostate lemma ShapeAccumulatedAddFramed(shape: QueryShape, key: int)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.add == old(n.add) && n.localAdd == old(n.localAdd)
    ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key))
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      assert ShapeNodes(left) <= ShapeNodes(shape);
      assert ShapeNodes(right) <= ShapeNodes(shape);
      if key < node.key {
        ShapeAccumulatedAddFramed(left, key);
      } else if key > node.key {
        ShapeAccumulatedAddFramed(right, key);
      }
  }

  twostate lemma ShapePushPreservesAccumulatedAdd(shape: QueryShape, key: int)
    requires shape.QueryBranch?
    requires old(ShapeValid(shape))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires key == shape.node.key ||
      (key < shape.node.key && shape.left.QueryBranch?) ||
      (key > shape.node.key && shape.right.QueryBranch?)
    requires shape.node.add == 0 &&
      shape.node.localAdd == old(shape.node.localAdd + shape.node.add)
    requires shape.left.QueryBranch? ==>
      shape.left.node.add == old(shape.left.node.add + shape.node.add) &&
      shape.left.node.localAdd == old(shape.left.node.localAdd)
    requires shape.right.QueryBranch? ==>
      shape.right.node.add == old(shape.right.node.add + shape.node.add) &&
      shape.right.node.localAdd == old(shape.right.node.localAdd)
    requires forall n: QueryNode ::
      n in ShapeNodes(shape) &&
      n != shape.node && n != ShapeRoot(shape.left) && n != ShapeRoot(shape.right) ==>
        n.add == old(n.add) && n.localAdd == old(n.localAdd)
    ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key))
  {
    if key < shape.node.key {
      assert shape.left.QueryBranch?;
      assert ShapeNodes(shape.left.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.left.right) <= ShapeNodes(shape);
      assert ShapeNodes(shape.left.left) * {shape.node, shape.left.node,
        ShapeRoot(shape.right)} == {};
      assert ShapeNodes(shape.left.right) * {shape.node, shape.left.node,
        ShapeRoot(shape.right)} == {};
      ShapeAccumulatedAddFramed(shape.left.left, key);
      ShapeAccumulatedAddFramed(shape.left.right, key);
    } else if key > shape.node.key {
      assert shape.right.QueryBranch?;
      assert ShapeNodes(shape.right.left) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right.right) <= ShapeNodes(shape);
      assert ShapeNodes(shape.right.left) * {shape.node, ShapeRoot(shape.left),
        shape.right.node} == {};
      assert ShapeNodes(shape.right.right) * {shape.node, ShapeRoot(shape.left),
        shape.right.node} == {};
      ShapeAccumulatedAddFramed(shape.right.left, key);
      ShapeAccumulatedAddFramed(shape.right.right, key);
    }
  }

  twostate lemma ShapeRotateRightPreservesAdd(shape: QueryShape, key: int)
    requires shape.QueryBranch? && shape.left.QueryBranch?
    requires old(ShapeOrdered(shape))
    requires old(shape.node.add) == 0 && old(shape.left.node.add) == 0
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.add == old(n.add) && n.localAdd == old(n.localAdd)
    ensures ShapeAccumulatedAdd(QueryBranch(shape.left.node, shape.left.left,
      QueryBranch(shape.node, shape.left.right, shape.right)), key) ==
      old(ShapeAccumulatedAdd(shape, key))
  {
    assert shape.left.node.key < shape.node.key;
    assert ShapeNodes(shape.left.left) <= ShapeNodes(shape);
    assert ShapeNodes(shape.left.right) <= ShapeNodes(shape);
    assert ShapeNodes(shape.right) <= ShapeNodes(shape);
    ShapeAccumulatedAddFramed(shape.left.left, key);
    ShapeAccumulatedAddFramed(shape.left.right, key);
    ShapeAccumulatedAddFramed(shape.right, key);
  }

  twostate lemma ShapeRotateLeftPreservesAdd(shape: QueryShape, key: int)
    requires shape.QueryBranch? && shape.right.QueryBranch?
    requires old(ShapeOrdered(shape))
    requires old(shape.node.add) == 0 && old(shape.right.node.add) == 0
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==>
      n.add == old(n.add) && n.localAdd == old(n.localAdd)
    ensures ShapeAccumulatedAdd(QueryBranch(shape.right.node,
      QueryBranch(shape.node, shape.left, shape.right.left), shape.right.right), key) ==
      old(ShapeAccumulatedAdd(shape, key))
  {
    assert shape.node.key < shape.right.node.key;
    assert ShapeNodes(shape.left) <= ShapeNodes(shape);
    assert ShapeNodes(shape.right.left) <= ShapeNodes(shape);
    assert ShapeNodes(shape.right.right) <= ShapeNodes(shape);
    ShapeAccumulatedAddFramed(shape.left, key);
    ShapeAccumulatedAddFramed(shape.right.left, key);
    ShapeAccumulatedAddFramed(shape.right.right, key);
  }

  twostate lemma ShapeGraftPreservesExistingAdd(shape: QueryShape,
      new newChild: QueryShape, isLeft: bool, key: int)
    requires shape.QueryBranch? && old(ShapeOrdered(shape))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires shape.node.add == old(shape.node.add) &&
      shape.node.localAdd == old(shape.node.localAdd)
    requires forall n: QueryNode ::
      n in ShapeNodes(if isLeft then shape.left else shape.right) ==>
      ShapeAccumulatedAdd(newChild, n.key) ==
        old(ShapeAccumulatedAdd(if isLeft then shape.left else shape.right, n.key))
    requires forall n: QueryNode ::
      n in ShapeNodes(if isLeft then shape.right else shape.left) ==>
      n.add == old(n.add) && n.localAdd == old(n.localAdd)
    requires exists n: QueryNode :: n in ShapeNodes(shape) && n.key == key
    ensures ShapeAccumulatedAdd(
      if isLeft then QueryBranch(shape.node, newChild, shape.right)
      else QueryBranch(shape.node, shape.left, newChild), key) ==
      old(ShapeAccumulatedAdd(shape, key))
  {
    if isLeft {
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      ShapeAccumulatedAddFramed(shape.right, key);
    } else {
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      ShapeAccumulatedAddFramed(shape.left, key);
    }
  }

  lemma ShapeAccumulatedAddSame(first: QueryShape, second: QueryShape, key: int)
    requires ShapeLinked(first) && ShapeLinked(second)
    requires ShapeRoot(first) == ShapeRoot(second)
    ensures ShapeAccumulatedAdd(first, key) == ShapeAccumulatedAdd(second, key)
    decreases first
  {
    match first
    case QueryEmpty =>
      assert second.QueryEmpty?;
    case QueryBranch(node, left, right) =>
      assert second.QueryBranch?;
      if key < node.key {
        ShapeAccumulatedAddSame(left, second.left, key);
      } else if key > node.key {
        ShapeAccumulatedAddSame(right, second.right, key);
      }
  }

  ghost predicate ShapeValid(shape: QueryShape)
    reads ShapeNodes(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => true
    case QueryBranch(node, left, right) =>
      node.left == ShapeRoot(left) && node.right == ShapeRoot(right) &&
      node !in ShapeNodes(left) && node !in ShapeNodes(right) &&
      ShapeNodes(left) * ShapeNodes(right) == {} &&
      node.CacheValid() &&
      ShapeValid(left) && ShapeValid(right)
  }

  ghost predicate ShapeBucketsValid(shape: QueryShape)
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    forall node: QueryNode :: node in ShapeNodes(shape) ==> node.BucketValid()
  }

  lemma ShapeValidIsLinked(shape: QueryShape)
    requires ShapeValid(shape)
    ensures ShapeLinked(shape)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(_, left, right) =>
      ShapeValidIsLinked(left);
      ShapeValidIsLinked(right);
  }

  ghost predicate ShapeHasMatch(shape: QueryShape, value: int, cutoff: int, accumulated: int)
    requires ShapeValid(shape)
    reads *
    decreases shape
  {
    match shape
    case QueryEmpty => false
    case QueryBranch(node, left, right) =>
      (node.BucketValid() &&
        (exists i: nat :: i < node.count && node.key <= value &&
          node.items[i].maxCap >= value &&
          node.items[i].baseScore + node.localAdd + node.add + accumulated > cutoff)) ||
      ShapeHasMatch(left, value, cutoff, accumulated + node.add) ||
      ShapeHasMatch(right, value, cutoff, accumulated + node.add)
  }

  ghost function BucketMatchIds(entries: seq<QueryEntry?>, value: int, cutoff: int,
      accumulated: int): seq<int>
    requires forall i: nat :: i < |entries| ==> entries[i] != null
    decreases |entries|
  {
    if |entries| == 0 then []
    else
      (if entries[0].maxCap >= value && entries[0].baseScore + accumulated > cutoff
       then [entries[0].id] else []) +
      BucketMatchIds(entries[1..], value, cutoff, accumulated)
  }

  ghost function ShapeMatchIds(shape: QueryShape, value: int, cutoff: int,
      accumulated: int): seq<int>
    requires ShapeValid(shape) && ShapeBucketsValid(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => []
    case QueryBranch(node, left, right) =>
      assert node in ShapeNodes(shape);
      assert node.BucketValid();
      ShapeMatchIds(left, value, cutoff, accumulated + node.add) +
      (if node.key <= value then
        BucketMatchIds(node.items[..node.count], value, cutoff,
          accumulated + node.add + node.localAdd)
       else []) +
      ShapeMatchIds(right, value, cutoff, accumulated + node.add)
  }

  lemma BucketMatchIdsEmpty(entries: seq<QueryEntry?>, value: int, cutoff: int,
      accumulated: int)
    requires forall i: nat :: i < |entries| ==> entries[i] != null
    requires forall i: nat :: i < |entries| ==>
      entries[i].maxCap < value || entries[i].baseScore + accumulated <= cutoff
    ensures BucketMatchIds(entries, value, cutoff, accumulated) == []
    decreases |entries|
  {
    if |entries| > 0 {
      BucketMatchIdsEmpty(entries[1..], value, cutoff, accumulated);
    }
  }

  lemma BucketMatchIdsAppend(entries: seq<QueryEntry?>, item: QueryEntry,
      value: int, cutoff: int, accumulated: int)
    requires forall i: nat :: i < |entries| ==> entries[i] != null
    ensures BucketMatchIds(entries + [item], value, cutoff, accumulated) ==
      BucketMatchIds(entries, value, cutoff, accumulated) +
        (if item.maxCap >= value && item.baseScore + accumulated > cutoff
         then [item.id] else [])
    decreases |entries|
  {
    if |entries| > 0 {
      assert (entries + [item])[1..] == entries[1..] + [item];
      BucketMatchIdsAppend(entries[1..], item, value, cutoff, accumulated);
      assert BucketMatchIds(entries + [item], value, cutoff, accumulated) ==
        (if entries[0].maxCap >= value && entries[0].baseScore + accumulated > cutoff
         then [entries[0].id] else []) +
          BucketMatchIds(entries[1..] + [item], value, cutoff, accumulated);
    }
  }

  lemma ShapeNoMatchIds(shape: QueryShape, value: int, cutoff: int, accumulated: int)
    requires ShapeValid(shape) && ShapeBucketsValid(shape)
    requires !ShapeHasMatch(shape, value, cutoff, accumulated)
    ensures ShapeMatchIds(shape, value, cutoff, accumulated) == []
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeNoMatchIds(left, value, cutoff, accumulated + node.add);
      ShapeNoMatchIds(right, value, cutoff, accumulated + node.add);
      if node.key <= value {
        assert node in ShapeNodes(shape);
        assert node.BucketValid();
        BucketMatchIdsEmpty(node.items[..node.count], value, cutoff,
          accumulated + node.add + node.localAdd);
      }
  }

  twostate lemma ShapeMatchIdsFramed(shape: QueryShape, value: int, cutoff: int,
      accumulated: int)
    requires old(ShapeValid(shape) && ShapeBucketsValid(shape))
    requires ShapeValid(shape) && ShapeBucketsValid(shape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires unchanged(ShapeNodes(shape), old(ShapeArrays(shape)))
    ensures ShapeMatchIds(shape, value, cutoff, accumulated) ==
      old(ShapeMatchIds(shape, value, cutoff, accumulated))
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      assert ShapeNodes(left) <= ShapeNodes(shape) && ShapeNodes(right) <= ShapeNodes(shape);
      assert ShapeArrays(left) <= ShapeArrays(shape) && ShapeArrays(right) <= ShapeArrays(shape);
      ShapeMatchIdsFramed(left, value, cutoff, accumulated + node.add);
      ShapeMatchIdsFramed(right, value, cutoff, accumulated + node.add);
  }

  ghost predicate ShapeOrdered(shape: QueryShape)
    reads ShapeNodes(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => true
    case QueryBranch(node, left, right) =>
      (forall child: QueryNode :: child in ShapeNodes(left) ==> child.key < node.key) &&
      (forall child: QueryNode :: child in ShapeNodes(right) ==> node.key < child.key) &&
      ShapeOrdered(left) && ShapeOrdered(right)
  }

  lemma ShapeOrderedBranch(node: QueryNode, left: QueryShape, right: QueryShape)
    requires ShapeOrdered(left) && ShapeOrdered(right)
    requires forall child: QueryNode :: child in ShapeNodes(left) ==> child.key < node.key
    requires forall child: QueryNode :: child in ShapeNodes(right) ==> node.key < child.key
    ensures ShapeOrdered(QueryBranch(node, left, right))
  {
  }

  ghost predicate ShapeHeapOrdered(shape: QueryShape)
    reads ShapeNodes(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => true
    case QueryBranch(node, left, right) =>
      (left.QueryBranch? ==> left.node in ShapeNodes(left) && left.node.priority <= node.priority) &&
      (right.QueryBranch? ==> right.node in ShapeNodes(right) && right.node.priority <= node.priority) &&
      ShapeHeapOrdered(left) && ShapeHeapOrdered(right)
  }

  ghost predicate ShapeHeapRebalanceReady(shape: QueryShape, isLeft: bool)
    requires shape.QueryBranch?
    reads *
  {
    ShapeHeapOrdered(shape.left) && ShapeHeapOrdered(shape.right) &&
    (if isLeft then
      (shape.right.QueryBranch? ==> shape.right.node.priority <= shape.node.priority) &&
      (shape.left.QueryBranch? && shape.left.node.priority > shape.node.priority &&
        shape.left.right.QueryBranch? ==>
          shape.left.right.node.priority <= shape.node.priority)
    else
      (shape.left.QueryBranch? ==> shape.left.node.priority <= shape.node.priority) &&
      (shape.right.QueryBranch? && shape.right.node.priority > shape.node.priority &&
        shape.right.left.QueryBranch? ==>
          shape.right.left.node.priority <= shape.node.priority))
  }

  lemma ShapeHeapPriorityBound(shape: QueryShape, bound: int)
    requires ShapeHeapOrdered(shape)
    requires shape.QueryBranch? ==> shape.node.priority <= bound
    ensures forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority <= bound
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeHeapPriorityBound(left, bound);
      ShapeHeapPriorityBound(right, bound);
  }

  ghost function ShapeSplitLow(shape: QueryShape, key: int): QueryShape
    decreases shape
  {
    match shape
    case QueryEmpty => QueryEmpty
    case QueryBranch(node, left, right) =>
      if key < node.key then ShapeSplitLow(left, key)
      else QueryBranch(node, left, ShapeSplitLow(right, key))
  }

  ghost function ShapeSplitHigh(shape: QueryShape, key: int): QueryShape
    decreases shape
  {
    match shape
    case QueryEmpty => QueryEmpty
    case QueryBranch(node, left, right) =>
      if key < node.key then QueryBranch(node, ShapeSplitHigh(left, key), right)
      else ShapeSplitHigh(right, key)
  }

  lemma {:isolate_assertions} ShapeSplitProperties(shape: QueryShape, key: int)
    requires ShapeOrdered(shape) && ShapeOwned(shape)
    requires ShapeHeapOrdered(shape)
    ensures ShapeNodes(ShapeSplitLow(shape, key)) ==
      (set n: QueryNode | n in ShapeNodes(shape) && n.key <= key)
    ensures ShapeNodes(ShapeSplitHigh(shape, key)) ==
      (set n: QueryNode | n in ShapeNodes(shape) && key < n.key)
    ensures ShapeOrdered(ShapeSplitLow(shape, key)) &&
      ShapeOrdered(ShapeSplitHigh(shape, key))
    ensures ShapeOwned(ShapeSplitLow(shape, key)) &&
      ShapeOwned(ShapeSplitHigh(shape, key))
    ensures ShapeHeapOrdered(ShapeSplitLow(shape, key)) &&
      ShapeHeapOrdered(ShapeSplitHigh(shape, key))
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      if key < node.key {
        ShapeSplitProperties(left, key);
        ShapeHeapPriorityBound(left, node.priority);
      } else {
        ShapeSplitProperties(right, key);
        ShapeHeapPriorityBound(right, node.priority);
      }
  }

  lemma ShapeSplitMergePreconditions(shape: QueryShape, key: int)
    requires ShapeOrdered(shape) && ShapeOwned(shape) && ShapeHeapOrdered(shape)
    ensures ShapeNodes(ShapeSplitLow(shape, key)) *
      ShapeNodes(ShapeSplitHigh(shape, key)) == {}
    ensures ShapeArrays(ShapeSplitLow(shape, key)) *
      ShapeArrays(ShapeSplitHigh(shape, key)) == {}
    ensures forall low, high: QueryNode ::
      (low in ShapeNodes(ShapeSplitLow(shape, key)) &&
       high in ShapeNodes(ShapeSplitHigh(shape, key))) ==> low.key < high.key
  {
    ShapeSplitProperties(shape, key);
    if ShapeArrays(ShapeSplitLow(shape, key)) *
        ShapeArrays(ShapeSplitHigh(shape, key)) != {} {
      var items :| items in ShapeArrays(ShapeSplitLow(shape, key)) &&
        items in ShapeArrays(ShapeSplitHigh(shape, key));
      var low :| low in ShapeNodes(ShapeSplitLow(shape, key)) && low.items == items;
      var high :| high in ShapeNodes(ShapeSplitHigh(shape, key)) && high.items == items;
      assert low != high;
      assert low in ShapeNodes(shape) && high in ShapeNodes(shape);
      assert low.items != high.items;
    }
  }

  lemma ShapeHeapRotateRight(shape: QueryShape)
    requires shape.QueryBranch? && shape.left.QueryBranch?
    requires ShapeHeapOrdered(shape.left) && ShapeHeapOrdered(shape.right)
    requires shape.left.node.priority > shape.node.priority
    requires shape.right.QueryBranch? ==> shape.right.node.priority <= shape.node.priority
    requires shape.left.right.QueryBranch? ==>
      shape.left.right.node.priority <= shape.node.priority
    ensures ShapeHeapOrdered(QueryBranch(shape.left.node, shape.left.left,
      QueryBranch(shape.node, shape.left.right, shape.right)))
  {
  }

  lemma ShapeHeapRotateLeft(shape: QueryShape)
    requires shape.QueryBranch? && shape.right.QueryBranch?
    requires ShapeHeapOrdered(shape.left) && ShapeHeapOrdered(shape.right)
    requires shape.right.node.priority > shape.node.priority
    requires shape.left.QueryBranch? ==> shape.left.node.priority <= shape.node.priority
    requires shape.right.left.QueryBranch? ==>
      shape.right.left.node.priority <= shape.node.priority
    ensures ShapeHeapOrdered(QueryBranch(shape.right.node,
      QueryBranch(shape.node, shape.left, shape.right.left), shape.right.right))
  {
  }

  lemma ShapeValidBranch(node: QueryNode, left: QueryShape, right: QueryShape)
    requires node.left == ShapeRoot(left) && node.right == ShapeRoot(right)
    requires node !in ShapeNodes(left) && node !in ShapeNodes(right)
    requires ShapeNodes(left) * ShapeNodes(right) == {}
    requires node.CacheValid()
    requires ShapeValid(left) && ShapeValid(right)
    ensures ShapeValid(QueryBranch(node, left, right))
  {
  }

  twostate lemma ShapeArraysFramed(shape: QueryShape)
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.items == old(n.items)
    ensures ShapeArrays(shape) == old(ShapeArrays(shape))
  {
    forall a: array<QueryEntry?>
      ensures a in ShapeArrays(shape) <==> a in old(ShapeArrays(shape))
    {
      if a in ShapeArrays(shape) {
        var n :| n in ShapeNodes(shape) && n.items == a;
        assert a in old(ShapeArrays(shape));
      }
      if a in old(ShapeArrays(shape)) {
        var n :| n in ShapeNodes(shape) && old(n.items) == a;
        assert a in ShapeArrays(shape);
      }
    }
  }

  twostate lemma ShapeValidFramed(shape: QueryShape)
    requires old(ShapeValid(shape))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires unchanged(ShapeNodes(shape))
    ensures ShapeValid(shape)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(_, left, right) =>
      assert ShapeNodes(left) <= ShapeNodes(shape);
      assert ShapeNodes(right) <= ShapeNodes(shape);
      ShapeValidFramed(left);
      ShapeValidFramed(right);
  }

  twostate lemma ShapeHeapOrderedFramed(shape: QueryShape)
    requires old(ShapeHeapOrdered(shape))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
    ensures ShapeHeapOrdered(shape)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(_, left, right) =>
      assert ShapeNodes(left) <= ShapeNodes(shape);
      assert ShapeNodes(right) <= ShapeNodes(shape);
      ShapeHeapOrderedFramed(left);
      ShapeHeapOrderedFramed(right);
  }

  twostate lemma ShapeHeapGraftReady(shape: QueryShape, new child: QueryShape,
      new target: QueryNode, isLeft: bool)
    requires shape.QueryBranch? && old(ShapeHeapOrdered(shape))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> n.priority == old(n.priority)
    requires ShapeValid(child) && ShapeHeapOrdered(child)
    requires ShapeNodes(child) <=
      ShapeNodes(if isLeft then shape.left else shape.right) + {target}
    requires child.QueryBranch? && child.node.priority > shape.node.priority ==> child.node == target
    ensures ShapeHeapRebalanceReady(
      if isLeft then QueryBranch(shape.node, child, shape.right)
      else QueryBranch(shape.node, shape.left, child), isLeft)
  {
    ShapeHeapOrderedFramed(shape);
    ShapeHeapPriorityBound(shape, shape.node.priority);
    if isLeft {
      assert ShapeNodes(shape.right) <= ShapeNodes(shape);
      ShapeHeapOrderedFramed(shape.right);
      if child.QueryBranch? && child.node.priority > shape.node.priority &&
          child.right.QueryBranch? {
        assert target == child.node && target !in ShapeNodes(child.right);
        assert child.right.node in ShapeNodes(child.right);
        assert child.right.node in ShapeNodes(shape);
      }
    } else {
      assert ShapeNodes(shape.left) <= ShapeNodes(shape);
      ShapeHeapOrderedFramed(shape.left);
      if child.QueryBranch? && child.node.priority > shape.node.priority &&
          child.left.QueryBranch? {
        assert target == child.node && target !in ShapeNodes(child.left);
        assert child.left.node in ShapeNodes(child.left);
        assert child.left.node in ShapeNodes(shape);
      }
    }
  }

  twostate lemma ShapeRootAddShift(shape: QueryShape, key: int, delta: int)
    requires shape.QueryBranch?
    requires forall n: QueryNode :: n in ShapeNodes(shape) ==> old(allocated(n))
    requires shape.node.add == old(shape.node.add) + delta
    requires shape.node.localAdd == old(shape.node.localAdd)
    requires forall n: QueryNode :: n in ShapeNodes(shape.left) + ShapeNodes(shape.right) ==>
      n.add == old(n.add) && n.localAdd == old(n.localAdd)
    ensures ShapeAccumulatedAdd(shape, key) == old(ShapeAccumulatedAdd(shape, key)) + delta
  {
    assert ShapeNodes(shape.left) <= ShapeNodes(shape);
    assert ShapeNodes(shape.right) <= ShapeNodes(shape);
    if key < shape.node.key {
      ShapeAccumulatedAddFramed(shape.left, key);
    } else if key > shape.node.key {
      ShapeAccumulatedAddFramed(shape.right, key);
    }
  }

  lemma ShapeAboveHasNoMatch(shape: QueryShape, value: int, cutoff: int, accumulated: int)
    requires ShapeValid(shape)
    requires forall node: QueryNode :: node in ShapeNodes(shape) ==> value < node.key
    ensures !ShapeHasMatch(shape, value, cutoff, accumulated)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeAboveHasNoMatch(left, value, cutoff, accumulated + node.add);
      ShapeAboveHasNoMatch(right, value, cutoff, accumulated + node.add);
  }

  lemma ShapeSkipRight(shape: QueryShape, value: int, cutoff: int, accumulated: int)
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeRoot(shape) != null
    requires value < ShapeRoot(shape).key
    ensures !ShapeHasMatch(shape, value, cutoff, accumulated) ==
      !ShapeHasMatch(shape.left, value, cutoff, accumulated + ShapeRoot(shape).add)
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeAboveHasNoMatch(right, value, cutoff, accumulated + node.add);
  }

  lemma ShapeRootInNodes(shape: QueryShape)
    ensures ShapeRoot(shape) == null || ShapeRoot(shape) in ShapeNodes(shape)
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(_, _, _) =>
  }

  lemma ShapeRootNullIsEmpty(shape: QueryShape)
    requires ShapeRoot(shape) == null
    ensures shape.QueryEmpty?
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(_, _, _) =>
      assert ShapeRoot(shape) != null;
  }

  lemma ShapePushPreconditions(shape: QueryShape)
    requires ShapeValid(shape) && ShapeRoot(shape) != null
    ensures ShapeRoot(shape).left != ShapeRoot(shape) && ShapeRoot(shape).right != ShapeRoot(shape)
    ensures ShapeRoot(shape).left == null || ShapeRoot(shape).right == null ||
      ShapeRoot(shape).left != ShapeRoot(shape).right
    ensures ShapeRoot(shape).left == null ||
      ((ShapeRoot(shape).left.left == null ||
        ShapeRoot(shape).left.left !in {ShapeRoot(shape), ShapeRoot(shape).left, ShapeRoot(shape).right}) &&
       (ShapeRoot(shape).left.right == null ||
        ShapeRoot(shape).left.right !in {ShapeRoot(shape), ShapeRoot(shape).left, ShapeRoot(shape).right}))
    ensures ShapeRoot(shape).right == null ||
      ((ShapeRoot(shape).right.left == null ||
        ShapeRoot(shape).right.left !in {ShapeRoot(shape), ShapeRoot(shape).left, ShapeRoot(shape).right}) &&
       (ShapeRoot(shape).right.right == null ||
        ShapeRoot(shape).right.right !in {ShapeRoot(shape), ShapeRoot(shape).left, ShapeRoot(shape).right}))
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeRootInNodes(left);
      ShapeRootInNodes(right);
      match left
      case QueryEmpty =>
      case QueryBranch(_, ll, lr) =>
        ShapeRootInNodes(ll);
        ShapeRootInNodes(lr);
      match right
      case QueryEmpty =>
      case QueryBranch(_, rl, rr) =>
        ShapeRootInNodes(rl);
        ShapeRootInNodes(rr);
  }

  lemma ShapePrunes(shape: QueryShape, value: int, cutoff: int, accumulated: int)
    requires ShapeValid(shape) && ShapeRoot(shape) != null
    requires ShapeBucketsValid(shape)
    requires ShapeRoot(shape).subtreeCap < value ||
      ShapeRoot(shape).subtreeMax + accumulated <= cutoff
    ensures !ShapeHasMatch(shape, value, cutoff, accumulated)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      ShapeRootInNodes(shape);
      assert node in ShapeNodes(shape);
      assert node.BucketValid();
      node.CachePrunes(value, cutoff, accumulated);
      if node.left != null {
        ShapePrunes(left, value, cutoff, accumulated + node.add);
      }
      if node.right != null {
        ShapePrunes(right, value, cutoff, accumulated + node.add);
      }
  }

  lemma ShapeNodeCacheValid(shape: QueryShape, target: QueryNode)
      requires ShapeValid(shape) && target in ShapeNodes(shape)
      ensures target.CacheValid()
      decreases shape
  {
      match shape
      case QueryEmpty =>
        assert false;
      case QueryBranch(node, left, right) =>
        if target == node {
          assert node.CacheValid();
        } else if target in ShapeNodes(left) {
          ShapeNodeCacheValid(left, target);
        } else {
          assert target in ShapeNodes(right);
          ShapeNodeCacheValid(right, target);
        }
  }

}
