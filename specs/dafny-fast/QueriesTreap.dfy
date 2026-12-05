module FastQueriesTreap {
  ghost function MaxInt(a: int, b: int): int {
    if a >= b then a else b
  }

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
    reads *
    decreases shape
  {
    match shape
    case QueryEmpty => true
    case QueryBranch(node, left, right) =>
      (left.QueryBranch? ==> left.node.priority <= node.priority) &&
      (right.QueryBranch? ==> right.node.priority <= node.priority) &&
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

  class QueryEntry {
    const id: int
    const baseScore: int
    const maxCap: int

    constructor(id: int, baseScore: int, maxCap: int)
      ensures this.id == id && this.baseScore == baseScore && this.maxCap == maxCap
    {
      this.id, this.baseScore, this.maxCap := id, baseScore, maxCap;
    }
  }

  class QueryNode {
    const key: int
    var priority: int
    var add: int
    var localAdd: int
    var items: array<QueryEntry?>
    var count: nat
    var localMax: int
    var localCap: int
    var subtreeMax: int
    var subtreeCap: int
    var left: QueryNode?
    var right: QueryNode?

    ghost function ExpectedMax(): int
      reads this, this.left, this.right
    {
      MaxInt(
        if this.left == null then this.localMax + this.localAdd
        else MaxInt(this.localMax + this.localAdd, this.left.subtreeMax),
        if this.right == null then this.localMax + this.localAdd else this.right.subtreeMax)
        + this.add
    }

    ghost function ExpectedCap(): int
      reads this, this.left, this.right
    {
      MaxInt(
        if this.left == null then this.localCap else MaxInt(this.localCap, this.left.subtreeCap),
        if this.right == null then this.localCap else this.right.subtreeCap)
    }

    ghost predicate CacheValid()
      reads this, this.left, this.right
    {
      this.subtreeMax == this.ExpectedMax() && this.subtreeCap == this.ExpectedCap()
    }

    ghost predicate BucketValid()
      reads this, this.items
    {
      0 < this.items.Length && this.count <= this.items.Length &&
      (forall i: nat :: i < this.count ==> this.items[i] != null) &&
      (this.count > 0 ==>
        (forall i: nat :: i < this.count ==>
          this.items[i].baseScore <= this.localMax && this.items[i].maxCap <= this.localCap) &&
        (exists i: nat :: i < this.count && this.items[i].baseScore == this.localMax) &&
        (exists i: nat :: i < this.count && this.items[i].maxCap == this.localCap))
    }

    lemma CacheBounds()
      requires this.BucketValid() && this.CacheValid()
      ensures forall i: nat :: i < this.count ==>
        this.items[i].baseScore + this.localAdd + this.add <= this.subtreeMax &&
        this.items[i].maxCap <= this.subtreeCap
      ensures this.left != null ==>
        this.left.subtreeMax + this.add <= this.subtreeMax &&
        this.left.subtreeCap <= this.subtreeCap
      ensures this.right != null ==>
        this.right.subtreeMax + this.add <= this.subtreeMax &&
        this.right.subtreeCap <= this.subtreeCap
    {
    }

    lemma CachePrunes(value: int, cutoff: int, accumulated: int)
      requires this.BucketValid() && this.CacheValid()
      requires this.subtreeCap < value || this.subtreeMax + accumulated <= cutoff
      ensures forall i: nat :: i < this.count ==>
        this.items[i].maxCap < value ||
          this.items[i].baseScore + this.localAdd + this.add + accumulated <= cutoff
      ensures this.left != null ==>
        this.left.subtreeCap < value || this.left.subtreeMax + this.add + accumulated <= cutoff
      ensures this.right != null ==>
        this.right.subtreeCap < value || this.right.subtreeMax + this.add + accumulated <= cutoff
    {
      this.CacheBounds();
    }

    constructor(key: int, id: int, baseScore: int, maxCap: int)
      ensures this.BucketValid()
      ensures this.CacheValid()
      ensures this.count == 1 && this.items[0] != null
      ensures this.items[0].id == id && this.items[0].baseScore == baseScore
      ensures this.items[0].maxCap == maxCap
      ensures fresh(this.items) && fresh(this.items[0])
      ensures this.left == null && this.right == null && this.add == 0 && this.localAdd == 0
      ensures this.localMax == baseScore && this.localCap == maxCap
      ensures this.subtreeMax == baseScore && this.subtreeCap == maxCap
      ensures this.key == key
      ensures this.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
    {
      this.key := key;
      this.priority := ((key + 1) * 1103515245 + 12345) % 2147483647;
      this.add, this.localAdd := 0, 0;
      var entries := new QueryEntry?[4];
      entries[0] := new QueryEntry(id, baseScore, maxCap);
      this.items := entries;
      this.count := 1;
      this.localMax, this.localCap := baseScore, maxCap;
      this.subtreeMax, this.subtreeCap := baseScore, maxCap;
      this.left, this.right := null, null;
    }

    method Insert(id: int, baseScore: int, maxCap: int)
      requires this.BucketValid() && this.count > 0
      modifies this, this.items
      ensures this.BucketValid()
      ensures this.count == old(this.count) + 1
      ensures this.items[..old(this.count)] == old(this.items[..this.count])
      ensures this.items[old(this.count)] != null && fresh(this.items[old(this.count)])
      ensures this.items[old(this.count)].id == id
      ensures this.items[old(this.count)].baseScore == baseScore
      ensures this.items[old(this.count)].maxCap == maxCap
      ensures this.items == old(this.items) || fresh(this.items)
      ensures old(this.count) == old(this.items.Length) ==> fresh(this.items)
      ensures old(this.count) < old(this.items.Length) ==> this.items == old(this.items)
      ensures this.key == old(this.key) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.add == old(this.add) && this.localAdd == old(this.localAdd)
      ensures this.subtreeMax == old(this.subtreeMax) && this.subtreeCap == old(this.subtreeCap)
    {
      ghost var maxIndex: nat :| maxIndex < this.count && this.items[maxIndex].baseScore == this.localMax;
      ghost var capIndex: nat :| capIndex < this.count && this.items[capIndex].maxCap == this.localCap;
      ghost var previousCount := this.count;
      if this.count == this.items.Length {
        var expanded := new QueryEntry?[2 * this.items.Length];
        var index := 0;
        while index < this.count
          modifies expanded
          invariant 0 <= index <= this.count
          invariant expanded.Length == 2 * this.items.Length
          invariant forall i: nat :: i < index ==> expanded[i] == this.items[i]
        {
          expanded[index] := this.items[index];
          index := index + 1;
        }
        this.items := expanded;
      }
      this.items[this.count] := new QueryEntry(id, baseScore, maxCap);
      this.count := this.count + 1;
      if baseScore > this.localMax { this.localMax := baseScore; }
      if maxCap > this.localCap { this.localCap := maxCap; }
      if baseScore <= old(this.localMax) {
        assert this.items[maxIndex].baseScore == this.localMax;
      } else {
        assert this.items[previousCount].baseScore == this.localMax;
      }
      if maxCap <= old(this.localCap) {
        assert this.items[capIndex].maxCap == this.localCap;
      } else {
        assert this.items[previousCount].maxCap == this.localCap;
      }
    }

    method {:isolate_assertions} Delete(id: int)
      requires this.BucketValid()
      modifies this, this.items
      ensures this.BucketValid()
      ensures this.items == old(this.items)
      ensures (forall i: nat :: i < old(this.count) ==> old(this.items[i].id) != id) ==>
        this.items[..this.count] == old(this.items[..this.count]) && this.count == old(this.count)
      ensures (exists i: nat :: i < old(this.count) && old(this.items[i].id) == id) ==>
        (exists i: nat :: i < old(this.count) && old(this.items[i].id) == id &&
          (forall j: nat :: j < i ==> old(this.items[j].id) != id) &&
          this.count + 1 == old(this.count) &&
          this.items[..this.count] == old(this.items[..i]) + old(this.items[i + 1..this.count]))
      ensures this.key == old(this.key) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.add == old(this.add) && this.localAdd == old(this.localAdd)
      ensures this.subtreeMax == old(this.subtreeMax) && this.subtreeCap == old(this.subtreeCap)
    {
      ghost var before := this.items[..this.count];
      var index := 0;
      while index < this.count && this.items[index].id != id
        modifies {}
        invariant 0 <= index <= this.count
        invariant forall i: nat :: i < index ==> this.items[i].id != id
      { index := index + 1; }
      if index == this.count { return; }
      ghost var removed := index;
      while index + 1 < this.count
        modifies this.items
        invariant removed <= index < this.count
        invariant forall i: nat :: i < removed ==> this.items[i] == before[i]
        invariant forall i: nat :: removed <= i < index ==> this.items[i] == before[i + 1]
        invariant forall i: nat :: index < i < this.count ==> this.items[i] == before[i]
        invariant before[removed].id == id
        invariant forall i: nat :: i < removed ==> before[i].id != id
      {
        this.items[index] := this.items[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
      this.items[this.count] := null;
      assert this.items[..this.count] == before[..removed] + before[removed + 1..];
      assert forall i: nat :: i < this.count ==> this.items[i] != null;
      if this.count > 0 {
        var maximum := this.items[0].baseScore;
        var cap := this.items[0].maxCap;
        index := 1;
        while index < this.count
          modifies {}
          invariant 1 <= index <= this.count
          invariant forall i: nat :: i < index ==>
            this.items[i].baseScore <= maximum && this.items[i].maxCap <= cap
          invariant exists i: nat :: i < index && this.items[i].baseScore == maximum
          invariant exists i: nat :: i < index && this.items[i].maxCap == cap
        {
          var entry := this.items[index];
          if entry.baseScore > maximum { maximum := entry.baseScore; }
          if entry.maxCap > cap { cap := entry.maxCap; }
          index := index + 1;
        }
        this.localMax, this.localCap := maximum, cap;
      }
    }
  }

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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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
      ensures forall k: int :: ShapeAccumulatedAdd(joined, k) ==
        old(ShapeAccumulatedAdd(joined, k))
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
      ensures node != null && key != node.key &&
          (old(node.left) != null || old(node.right) != null) ==>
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
         else result.key == key && result.priority > old(node.priority) &&
           result.items[0] != null && result.items[0].id == id &&
           result.items[0].baseScore + result.localAdd + result.add + accumulated == effective &&
           result.items[0].maxCap == maxCap &&
           result.left == null && result.right == node &&
           node.left == null && node.right == null)
      ensures (node != null && key > node.key && old(node.left) == null &&
          old(node.right) == null) ==>
        (if ((key + 1) * 1103515245 + 12345) % 2147483647 <= old(node.priority)
         then result == node && node.right != null && node.right.key == key &&
           node.right.count == 1 && node.right.BucketValid() && node.right.CacheValid() &&
           node.right.items[0] != null && node.right.items[0].id == id &&
           node.right.items[0].baseScore + old(node.add) + accumulated == effective &&
           node.right.items[0].maxCap == maxCap
         else result.key == key && result.priority > old(node.priority) &&
           result.items[0] != null && result.items[0].id == id &&
           result.items[0].baseScore + result.localAdd + result.add + accumulated == effective &&
           result.items[0].maxCap == maxCap &&
           result.left == node && result.right == null &&
           node.left == null && node.right == null)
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
        set items: array<QueryEntry?> | node != null && items == node.items :: items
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
      ensures node.key == old(node.key) && node.priority == old(node.priority)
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

    method Add(key: int, id: int, effective: int, maxCap: int,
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
          (target in ShapeNodes(shape) ==> oldCount == old(target.count) &&
            target.items[..oldCount] == old(target.items[..target.count])) &&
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

    method Remove(key: int, id: int, ghost shape: QueryShape := QueryEmpty)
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
        assert unchanged@BeforeBucket(ShapeNodes(shape));
        assert unchanged@BeforeBucket(ShapeArrays(shape));
        ShapeMatchIdsFramed@BeforeBucket(shape, value, cutoff, accumulated);
        ShapeMatchIdsFramed@BeforeBucket(shape.left, value, cutoff, childAdd);
        ShapeMatchIdsFramed@BeforeBucket(shape.right, value, cutoff, childAdd);
        assert ShapeMatchIds(shape, value, cutoff, accumulated) == wanted;
        assert wanted == leftIds + bucketIds + rightIds;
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
      reads *
    {
      ShapeRoot(this.shape) == this.tree.root &&
      ShapeValid(this.shape) && ShapeOrdered(this.shape) && ShapeOwned(this.shape) &&
      ShapeBucketsValid(this.shape) && ShapeHeapOrdered(this.shape) &&
      (forall n: QueryNode :: n in ShapeNodes(this.shape) ==> n.count > 0)
    }

    constructor(capacity: nat)
      ensures this.Valid()
      ensures this.tree.root == null && this.shape == QueryEmpty
      ensures fresh(this.tree)
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
    {
      this.tree := new QueriesTreap(capacity);
      this.shape := QueryEmpty;
    }

    method Add(key: int, id: int, effective: int, maxCap: int) returns (target: QueryNode)
      requires this.Valid()
      requires forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      modifies this, this.tree, ShapeNodes(this.shape), ShapeArrays(this.shape)
      ensures this.Valid() && this.tree == old(this.tree)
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
      ensures forall n: QueryNode :: n in ShapeNodes(this.shape) ==> allocated(n)
      ensures ids == old(ShapeMatchIds(this.shape, value, cutoff, 0))
    {
      label BeforeCollect:
      ids := this.tree.CollectForValue(value, cutoff, this.shape);
      ShapeHeapOrderedFramed@BeforeCollect(this.shape);
    }
  }
}