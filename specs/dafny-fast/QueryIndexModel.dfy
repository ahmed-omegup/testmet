include "Indexes.dfy"
include "treaps/QueriesTreap.dfy"

module FastQueryIndexModel {
  import opened FastIndexes
  import opened FastQueryNodes
  import opened FastQueryShapes

  ghost function FramedAccumulatedAdd(shape: QueryShape, key: int): int
    reads ShapeNodes(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => 0
    case QueryBranch(node, left, right) =>
      node.add + (if key == node.key then node.localAdd
        else if key < node.key then FramedAccumulatedAdd(left, key)
        else FramedAccumulatedAdd(right, key))
  }

  lemma FramedAccumulatedAddEquals(shape: QueryShape, key: int)
    ensures FramedAccumulatedAdd(shape, key) == ShapeAccumulatedAdd(shape, key)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      if key < node.key {
        FramedAccumulatedAddEquals(left, key);
      } else if key > node.key {
        FramedAccumulatedAddEquals(right, key);
      }
  }

  ghost function ShapeEntries(shape: QueryShape): set<IndexEntry>
    requires ShapeBucketsValid(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    set node: QueryNode, i: nat |
      node in ShapeNodes(shape) && i < node.count :: NodeEntry(shape, node, i)
  }

  ghost function NodeEntry(shape: QueryShape, node: QueryNode, i: nat): IndexEntry
    requires ShapeBucketsValid(shape)
    requires node in ShapeNodes(shape) && i < node.count
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    IndexEntry(node.items[i].id, node.key, node.items[i].maxCap,
      node.items[i].baseScore + FramedAccumulatedAdd(shape, node.key))
  }

  ghost predicate ShapeIdsUnique(shape: QueryShape)
    requires ShapeBucketsValid(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    forall first: QueryNode, i: nat, second: QueryNode, j: nat ::
      first in ShapeNodes(shape) && second in ShapeNodes(shape) &&
      i < first.count && j < second.count &&
      first.items[i].id == second.items[j].id ==>
        first == second && i == j
  }

  lemma ShapeIdsUniqueImpliesEntriesUnique(shape: QueryShape)
    requires ShapeBucketsValid(shape) && ShapeIdsUnique(shape)
    ensures IdsUnique(ShapeEntries(shape))
  {
    forall first, second: IndexEntry |
        first in ShapeEntries(shape) && second in ShapeEntries(shape) && first.id == second.id
      ensures first == second
    {
      var firstNode: QueryNode, firstIndex: nat :|
        firstNode in ShapeNodes(shape) && firstIndex < firstNode.count &&
        first == IndexEntry(firstNode.items[firstIndex].id, firstNode.key,
          firstNode.items[firstIndex].maxCap,
          firstNode.items[firstIndex].baseScore + FramedAccumulatedAdd(shape, firstNode.key));
      var secondNode: QueryNode, secondIndex: nat :|
        secondNode in ShapeNodes(shape) && secondIndex < secondNode.count &&
        second == IndexEntry(secondNode.items[secondIndex].id, secondNode.key,
          secondNode.items[secondIndex].maxCap,
          secondNode.items[secondIndex].baseScore + FramedAccumulatedAdd(shape, secondNode.key));
      assert firstNode == secondNode && firstIndex == secondIndex;
    }
  }

  ghost function BucketEntries(key: int, items: seq<QueryEntry?>, accumulated: int):
      set<IndexEntry>
    requires forall i: nat :: i < |items| ==> items[i] != null
  {
    set item: QueryEntry? | item in items ::
      IndexEntry(item.id, key, item.maxCap, item.baseScore + accumulated)
  }

  ghost function NodeEntries(shape: QueryShape, node: QueryNode): set<IndexEntry>
    requires ShapeBucketsValid(shape) && node in ShapeNodes(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    set i: nat | i < node.count :: NodeEntry(shape, node, i)
  }

  lemma ShapeEntryHasNode(shape: QueryShape, entry: IndexEntry)
    requires ShapeBucketsValid(shape)
    ensures entry in ShapeEntries(shape) <==>
      exists node: QueryNode :: node in ShapeNodes(shape) && entry in NodeEntries(shape, node)
  {
    if entry in ShapeEntries(shape) {
      var node: QueryNode, i: nat :| node in ShapeNodes(shape) && i < node.count &&
        entry == NodeEntry(shape, node, i);
      assert node.items[i] in node.items[..node.count];
      assert entry in NodeEntries(shape, node);
    }
    if exists node: QueryNode :: node in ShapeNodes(shape) && entry in NodeEntries(shape, node) {
      var node: QueryNode :| node in ShapeNodes(shape) && entry in NodeEntries(shape, node);
      var i: nat :| i < node.count && entry == NodeEntry(shape, node, i);
      assert entry == NodeEntry(shape, node, i);
    }
  }

  lemma NodeEntriesAreBucket(shape: QueryShape, node: QueryNode)
    requires ShapeBucketsValid(shape) && node in ShapeNodes(shape)
    ensures NodeEntries(shape, node) ==
      BucketEntries(node.key, node.items[..node.count], FramedAccumulatedAdd(shape, node.key))
  {
    forall entry: IndexEntry
      ensures entry in NodeEntries(shape, node) <==>
        entry in BucketEntries(node.key, node.items[..node.count], FramedAccumulatedAdd(shape, node.key))
    {
      if entry in NodeEntries(shape, node) {
        var i: nat :| i < node.count && entry == NodeEntry(shape, node, i);
        assert node.items[i] in node.items[..node.count];
      }
      if entry in BucketEntries(node.key, node.items[..node.count],
          FramedAccumulatedAdd(shape, node.key)) {
        var item: QueryEntry? :| item in node.items[..node.count] &&
          entry == IndexEntry(item.id, node.key, item.maxCap,
            item.baseScore + FramedAccumulatedAdd(shape, node.key));
        var i: nat :| i < node.count && node.items[i] == item;
        assert entry == NodeEntry(shape, node, i);
      }
    }
  }

  ghost function TreeEntries(shape: QueryShape, accumulated: int): set<IndexEntry>
    requires ShapeBucketsValid(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
    decreases shape
  {
    match shape
    case QueryEmpty => {}
    case QueryBranch(node, left, right) =>
      TreeEntries(left, accumulated + node.add) +
      BucketEntries(node.key, node.items[..node.count], accumulated + node.add + node.localAdd) +
      TreeEntries(right, accumulated + node.add)
  }

  lemma BucketMatches(key: int, items: seq<QueryEntry?>, accumulated: int,
      value: int, cutoff: int, id: int)
    requires forall i: nat :: i < |items| ==> items[i] != null
    ensures (key <= value && id in BucketMatchIds(items, value, cutoff, accumulated)) <==>
      (exists entry: IndexEntry :: entry in BucketEntries(key, items, accumulated) &&
        entry.id == id && EntryMatches(entry, value, cutoff))
    decreases |items|
  {
    if |items| > 0 {
      BucketMatches(key, items[1..], accumulated, value, cutoff, id);
      assert items == [items[0]] + items[1..];
      assert BucketEntries(key, items, accumulated) ==
        {IndexEntry(items[0].id, key, items[0].maxCap, items[0].baseScore + accumulated)} +
          BucketEntries(key, items[1..], accumulated);
    }
  }

  ghost predicate DistinctIds(ids: seq<int>) {
    forall i: nat, j: nat :: i < j < |ids| ==> ids[i] != ids[j]
  }

  lemma DistinctIdsConcat(left: seq<int>, right: seq<int>)
    requires DistinctIds(left) && DistinctIds(right)
    requires forall id: int :: id in left ==> id !in right
    ensures DistinctIds(left + right)
  {
    forall i: nat, j: nat | i < j < |left + right|
      ensures (left + right)[i] != (left + right)[j]
    {
      if j < |left| {
        assert left[i] != left[j];
      } else if i < |left| {
        assert left[i] in left && right[j - |left|] in right;
      } else {
        assert right[i - |left|] != right[j - |left|];
      }
    }
  }

  lemma BucketMatchIdsDistinct(items: seq<QueryEntry?>, value: int, cutoff: int,
      accumulated: int)
    requires forall i: nat :: i < |items| ==> items[i] != null
    requires forall i: nat, j: nat :: i < j < |items| ==> items[i].id != items[j].id
    ensures DistinctIds(BucketMatchIds(items, value, cutoff, accumulated))
    decreases |items|
  {
    if |items| > 0 {
      BucketMatchIdsDistinct(items[1..], value, cutoff, accumulated);
      BucketMatches(value, items[1..], accumulated, value, cutoff, items[0].id);
      if items[0].id in BucketMatchIds(items[1..], value, cutoff, accumulated) {
        var entry: IndexEntry :| entry in BucketEntries(value, items[1..], accumulated) &&
          entry.id == items[0].id && EntryMatches(entry, value, cutoff);
        var item: QueryEntry? :| item in items[1..] &&
          entry == IndexEntry(item.id, value, item.maxCap, item.baseScore + accumulated);
        var i: nat :| 1 <= i < |items| && items[i] == item;
        assert items[0].id != items[i].id;
      }
    }
  }

  lemma TreeMatches(shape: QueryShape, accumulated: int, value: int, cutoff: int, id: int)
    requires ShapeValid(shape) && ShapeBucketsValid(shape)
    ensures (id in ShapeMatchIds(shape, value, cutoff, accumulated)) <==>
      (exists entry: IndexEntry :: entry in TreeEntries(shape, accumulated) &&
        entry.id == id && EntryMatches(entry, value, cutoff))
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      assert node in ShapeNodes(shape) && node.BucketValid();
      TreeMatches(left, accumulated + node.add, value, cutoff, id);
      BucketMatches(node.key, node.items[..node.count],
        accumulated + node.add + node.localAdd, value, cutoff, id);
      TreeMatches(right, accumulated + node.add, value, cutoff, id);
  }

  ghost predicate HasNodeEntry(shape: QueryShape, accumulated: int, entry: IndexEntry)
    requires ShapeBucketsValid(shape)
    reads ShapeNodes(shape), ShapeArrays(shape)
  {
    exists node: QueryNode, i: nat ::
      node in ShapeNodes(shape) && i < node.count &&
      entry == IndexEntry(node.items[i].id, node.key, node.items[i].maxCap,
        node.items[i].baseScore + accumulated + FramedAccumulatedAdd(shape, node.key))
  }

  lemma TreeEntryMembership(shape: QueryShape, accumulated: int, entry: IndexEntry)
    requires ShapeOrdered(shape) && ShapeBucketsValid(shape)
    ensures entry in TreeEntries(shape, accumulated) <==> HasNodeEntry(shape, accumulated, entry)
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      TreeEntryMembership(left, accumulated + node.add, entry);
      TreeEntryMembership(right, accumulated + node.add, entry);
      assert node in ShapeNodes(shape) && node.BucketValid();
      if entry in TreeEntries(shape, accumulated) {
        if entry in TreeEntries(left, accumulated + node.add) {
          var child: QueryNode, i: nat :| child in ShapeNodes(left) && i < child.count &&
            entry == IndexEntry(child.items[i].id, child.key, child.items[i].maxCap,
              child.items[i].baseScore + accumulated + node.add +
                FramedAccumulatedAdd(left, child.key));
          assert child.key < node.key;
        } else if entry in TreeEntries(right, accumulated + node.add) {
          var child: QueryNode, i: nat :| child in ShapeNodes(right) && i < child.count &&
            entry == IndexEntry(child.items[i].id, child.key, child.items[i].maxCap,
              child.items[i].baseScore + accumulated + node.add +
                FramedAccumulatedAdd(right, child.key));
          assert node.key < child.key;
        } else {
          assert entry in BucketEntries(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd);
          var item: QueryEntry? :| item in node.items[..node.count] &&
            entry == IndexEntry(item.id, node.key, item.maxCap,
              item.baseScore + accumulated + node.add + node.localAdd);
          var i: nat :| i < node.count && node.items[i] == item;
        }
      }
      if HasNodeEntry(shape, accumulated, entry) {
        var child: QueryNode, i: nat :| child in ShapeNodes(shape) && i < child.count &&
          entry == IndexEntry(child.items[i].id, child.key, child.items[i].maxCap,
            child.items[i].baseScore + accumulated + FramedAccumulatedAdd(shape, child.key));
        if child == node {
          assert entry in BucketEntries(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd);
        } else if child in ShapeNodes(left) {
          assert child.key < node.key;
          assert HasNodeEntry(left, accumulated + node.add, entry);
        } else {
          assert child in ShapeNodes(right) && node.key < child.key;
          assert HasNodeEntry(right, accumulated + node.add, entry);
        }
      }
  }

  lemma TreeEntriesAreShapeEntries(shape: QueryShape)
    requires ShapeOrdered(shape) && ShapeBucketsValid(shape)
    ensures TreeEntries(shape, 0) == ShapeEntries(shape)
  {
    forall entry: IndexEntry
      ensures entry in TreeEntries(shape, 0) <==> entry in ShapeEntries(shape)
    {
      TreeEntryMembership(shape, 0, entry);
      if HasNodeEntry(shape, 0, entry) {
        var node: QueryNode, i: nat :| node in ShapeNodes(shape) && i < node.count &&
          entry == IndexEntry(node.items[i].id, node.key, node.items[i].maxCap,
            node.items[i].baseScore + FramedAccumulatedAdd(shape, node.key));
        assert entry == NodeEntry(shape, node, i);
      }
      if entry in ShapeEntries(shape) {
        var node: QueryNode, i: nat :| node in ShapeNodes(shape) && i < node.count &&
          entry == NodeEntry(shape, node, i);
        assert HasNodeEntry(shape, 0, entry);
      }
    }
  }

  lemma ShapeMatchIdOrigin(shape: QueryShape, accumulated: int, value: int, cutoff: int, id: int)
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
    requires id in ShapeMatchIds(shape, value, cutoff, accumulated)
    ensures exists node: QueryNode, i: nat ::
      node in ShapeNodes(shape) && i < node.count && node.items[i].id == id
  {
    TreeMatches(shape, accumulated, value, cutoff, id);
    var entry: IndexEntry :| entry in TreeEntries(shape, accumulated) &&
      entry.id == id && EntryMatches(entry, value, cutoff);
    TreeEntryMembership(shape, accumulated, entry);
    var node: QueryNode, i: nat :| node in ShapeNodes(shape) && i < node.count &&
      entry == IndexEntry(node.items[i].id, node.key, node.items[i].maxCap,
        node.items[i].baseScore + accumulated + FramedAccumulatedAdd(shape, node.key));
  }

  lemma {:isolate_assertions} ShapeMatchIdsDistinct(shape: QueryShape,
      accumulated: int, value: int, cutoff: int)
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
    requires ShapeIdsUnique(shape)
    ensures DistinctIds(ShapeMatchIds(shape, value, cutoff, accumulated))
    decreases shape
  {
    match shape
    case QueryEmpty =>
    case QueryBranch(node, left, right) =>
      assert node in ShapeNodes(shape) && node.BucketValid();
      assert ShapeIdsUnique(left) && ShapeIdsUnique(right);
      ShapeMatchIdsDistinct(left, accumulated + node.add, value, cutoff);
      ShapeMatchIdsDistinct(right, accumulated + node.add, value, cutoff);
      BucketMatchIdsDistinct(node.items[..node.count], value, cutoff,
        accumulated + node.add + node.localAdd);
      ghost var leftIds := ShapeMatchIds(left, value, cutoff, accumulated + node.add);
      ghost var rightIds := ShapeMatchIds(right, value, cutoff, accumulated + node.add);
      ghost var bucketIds := if node.key <= value then
        BucketMatchIds(node.items[..node.count], value, cutoff,
          accumulated + node.add + node.localAdd) else [];
      forall id: int | id in leftIds
        ensures id !in bucketIds && id !in rightIds
      {
        ShapeMatchIdOrigin(left, accumulated + node.add, value, cutoff, id);
        var child: QueryNode, i: nat :| child in ShapeNodes(left) && i < child.count &&
          child.items[i].id == id;
        if id in bucketIds {
          BucketMatches(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd, value, cutoff, id);
          var entry: IndexEntry :| entry in BucketEntries(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd) && entry.id == id &&
            EntryMatches(entry, value, cutoff);
          var item: QueryEntry? :| item in node.items[..node.count] &&
            entry == IndexEntry(item.id, node.key, item.maxCap,
              item.baseScore + accumulated + node.add + node.localAdd);
          var j: nat :| j < node.count && node.items[j] == item;
          assert child == node;
          assert false;
        }
        if id in rightIds {
          ShapeMatchIdOrigin(right, accumulated + node.add, value, cutoff, id);
          var other: QueryNode, j: nat :| other in ShapeNodes(right) && j < other.count &&
            other.items[j].id == id;
          assert child == other;
          assert false;
        }
      }
      forall id: int | id in bucketIds
        ensures id !in rightIds
      {
        if id in rightIds {
          BucketMatches(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd, value, cutoff, id);
          var entry: IndexEntry :| entry in BucketEntries(node.key, node.items[..node.count],
            accumulated + node.add + node.localAdd) && entry.id == id &&
            EntryMatches(entry, value, cutoff);
          var item: QueryEntry? :| item in node.items[..node.count] &&
            entry == IndexEntry(item.id, node.key, item.maxCap,
              item.baseScore + accumulated + node.add + node.localAdd);
          var i: nat :| i < node.count && node.items[i] == item;
          ShapeMatchIdOrigin(right, accumulated + node.add, value, cutoff, id);
          var child: QueryNode, j: nat :| child in ShapeNodes(right) && j < child.count &&
            child.items[j].id == id;
          assert child == node;
          assert false;
        }
      }
      DistinctIdsConcat(leftIds, bucketIds);
      DistinctIdsConcat(leftIds + bucketIds, rightIds);
  }

  lemma ShapeMatchIdsAreEntries(shape: QueryShape, value: int, cutoff: int, id: int)
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
    ensures (id in ShapeMatchIds(shape, value, cutoff, 0)) <==>
      (exists entry: IndexEntry :: entry in ShapeEntries(shape) &&
        entry.id == id && EntryMatches(entry, value, cutoff))
  {
    TreeMatches(shape, 0, value, cutoff, id);
    TreeEntriesAreShapeEntries(shape);
  }

  lemma RemovedBucketMembers(before: seq<QueryEntry?>, after: seq<QueryEntry?>, id: int)
    requires forall i: nat :: i < |before| ==> before[i] != null
    requires forall i: nat, j: nat :: i < j < |before| ==> before[i].id != before[j].id
    requires RemovedFrom(before, after, id)
    ensures forall item: QueryEntry? :: item in after <==> item in before && item.id != id
  {
    if after != before {
      var index: nat :| index < |before| && before[index] != null &&
        before[index].id == id &&
        (forall j: nat :: j < index ==> before[j] != null && before[j].id != id) &&
        after == before[..index] + before[index + 1..];
      forall item: QueryEntry?
        ensures item in after <==> item in before && item.id != id
      {
        if item in after {
          var i: nat :| i < |after| && after[i] == item;
          var oldIndex := if i < index then i else i + 1;
          assert oldIndex < |before| && before[oldIndex] == item;
          if oldIndex < index {
            assert before[oldIndex].id != before[index].id;
          } else {
            assert before[index].id != before[oldIndex].id;
          }
        }
        if item in before && item.id != id {
          var i: nat :| i < |before| && before[i] == item;
          assert i != index;
          if i < index {
            assert item in before[..index];
          } else {
            assert item in before[index + 1..];
          }
        }
      }
    }
  }

  lemma RemovedBucketEntries(before: seq<QueryEntry?>, after: seq<QueryEntry?>,
      key: int, accumulated: int, id: int)
    requires forall i: nat :: i < |before| ==> before[i] != null
    requires forall i: nat, j: nat :: i < j < |before| ==> before[i].id != before[j].id
    requires forall i: nat :: i < |after| ==> after[i] != null
    requires RemovedFrom(before, after, id)
    ensures BucketEntries(key, after, accumulated) ==
      (set entry: IndexEntry | entry in BucketEntries(key, before, accumulated) && entry.id != id)
  {
    RemovedBucketMembers(before, after, id);
    forall entry: IndexEntry
      ensures entry in BucketEntries(key, after, accumulated) <==>
        entry in BucketEntries(key, before, accumulated) && entry.id != id
    {
      if entry in BucketEntries(key, after, accumulated) {
        var item: QueryEntry? :| item in after &&
          entry == IndexEntry(item.id, key, item.maxCap, item.baseScore + accumulated);
        assert item in before && item.id != id;
      }
      if entry in BucketEntries(key, before, accumulated) && entry.id != id {
        var item: QueryEntry? :| item in before &&
          entry == IndexEntry(item.id, key, item.maxCap, item.baseScore + accumulated);
        assert item.id != id && item in after;
      }
    }
  }

  lemma RemovedBucketDistinct(before: seq<QueryEntry?>, after: seq<QueryEntry?>, id: int)
    requires forall i: nat :: i < |before| ==> before[i] != null
    requires forall i: nat, j: nat :: i < j < |before| ==> before[i].id != before[j].id
    requires RemovedFrom(before, after, id)
    ensures forall i: nat :: i < |after| ==> after[i] in before
    ensures forall i: nat, j: nat :: i < j < |after| ==> after[i] != after[j]
  {
    RemovedBucketMembers(before, after, id);
    if after != before {
      var index: nat :| index < |before| && before[index] != null &&
        before[index].id == id &&
        (forall j: nat :: j < index ==> before[j] != null && before[j].id != id) &&
        after == before[..index] + before[index + 1..];
      forall i: nat, j: nat | i < j < |after|
        ensures after[i] != after[j]
      {
        var oldI := if i < index then i else i + 1;
        var oldJ := if j < index then j else j + 1;
        assert oldI < oldJ < |before|;
        assert after[i] == before[oldI] && after[j] == before[oldJ];
        assert before[oldI].id != before[oldJ].id;
      }
    }
  }

  twostate lemma NodeEntriesAfterRemove(before: QueryShape, new after: QueryShape,
      node: QueryNode, id: int)
    requires node in ShapeNodes(before) && node in ShapeNodes(after)
    requires old(allocated(node))
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires old(ShapeIdsUnique(before))
    requires old(NodeEntries(before, node) ==
      BucketEntries(node.key, node.items[..node.count], FramedAccumulatedAdd(before, node.key)))
    requires FramedAccumulatedAdd(after, node.key) == old(FramedAccumulatedAdd(before, node.key))
    requires RemovedFrom(old(node.items[..node.count]), node.items[..node.count], id)
    ensures NodeEntries(after, node) ==
      (set entry: IndexEntry | entry in old(NodeEntries(before, node)) && entry.id != id)
  {
    assert forall i: nat, j: nat :: i < j < |old(node.items[..node.count])| ==>
      old(node.items[..node.count])[i].id != old(node.items[..node.count])[j].id;
    NodeEntriesAreBucket(after, node);
    RemovedBucketEntries(old(node.items[..node.count]), node.items[..node.count],
      node.key, FramedAccumulatedAdd(after, node.key), id);
  }

  twostate lemma ShapeIdsUniqueAfterRemoval(before: QueryShape, new after: QueryShape)
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires old(ShapeIdsUnique(before))
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> old(allocated(node))
    requires ShapeNodes(after) <= ShapeNodes(before)
    requires forall node: QueryNode :: node in ShapeNodes(after) ==>
      forall i: nat :: i < node.count ==> node.items[i] in old(node.items[..node.count])
    requires forall node: QueryNode :: node in ShapeNodes(after) ==>
      forall i: nat, j: nat :: i < j < node.count ==> node.items[i] != node.items[j]
    ensures ShapeIdsUnique(after)
  {
    forall first: QueryNode, i: nat, second: QueryNode, j: nat |
        first in ShapeNodes(after) && second in ShapeNodes(after) &&
        i < first.count && j < second.count && first.items[i].id == second.items[j].id
      ensures first == second && i == j
    {
      var firstIndex: nat :| firstIndex < old(first.count) &&
        old(first.items[firstIndex]) == first.items[i];
      var secondIndex: nat :| secondIndex < old(second.count) &&
        old(second.items[secondIndex]) == second.items[j];
      assert old(first.items[firstIndex].id) == old(second.items[secondIndex].id);
      assert first == second && firstIndex == secondIndex;
      assert first.items[i] == second.items[j];
      if i < j {
        assert first.items[i] != first.items[j];
      } else if j < i {
        assert first.items[j] != first.items[i];
      }
    }
  }

  twostate lemma {:isolate_assertions} ShapeEntriesAfterRemove(before: QueryShape, new after: QueryShape,
      key: int, id: int)
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> old(allocated(node))
    requires ShapeNodes(after) <= ShapeNodes(before)
    requires forall node: QueryNode :: node in ShapeNodes(after) ==>
      NodeEntries(after, node) ==
        (set entry: IndexEntry | entry in old(NodeEntries(before, node)) &&
          (node.key != key || entry.id != id))
    requires forall node: QueryNode :: node in ShapeNodes(before) && node !in ShapeNodes(after) ==>
      (forall entry: IndexEntry :: entry in old(NodeEntries(before, node)) ==>
        node.key == key && entry.id == id)
    ensures ShapeEntries(after) ==
      old(set entry: IndexEntry | entry in ShapeEntries(before) &&
        !(entry.key == key && entry.id == id))
  {
    forall entry: IndexEntry
      ensures entry in ShapeEntries(after) <==>
        entry in old(ShapeEntries(before)) && !(entry.key == key && entry.id == id)
    {
      ShapeEntryHasNode(after, entry);
      if entry in ShapeEntries(after) {
        var node: QueryNode :| node in ShapeNodes(after) && entry in NodeEntries(after, node);
        assert entry in old(NodeEntries(before, node));
        assert entry.key == node.key;
        assert entry in old(ShapeEntries(before));
      }
      if entry in old(ShapeEntries(before)) && !(entry.key == key && entry.id == id) {
        var node: QueryNode :| node in ShapeNodes(before) && entry in old(NodeEntries(before, node));
        assert entry.key == node.key;
        assert node in ShapeNodes(after);
        assert entry in NodeEntries(after, node);
      }
    }
  }

  twostate lemma {:isolate_assertions} ShapeRemovalPreservesModel(before: QueryShape,
      new after: QueryShape, key: int, id: int)
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires old(ShapeIdsUnique(before))
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> old(allocated(node))
    requires ShapeNodes(after) <= ShapeNodes(before)
    requires forall node: QueryNode :: node in ShapeNodes(before) ==>
      old(NodeEntries(before, node) ==
        BucketEntries(node.key, node.items[..node.count], FramedAccumulatedAdd(before, node.key)))
    requires forall node: QueryNode :: node in ShapeNodes(before) && node.key != key ==>
      node in ShapeNodes(after) && node.count == old(node.count) &&
      node.items[..node.count] == old(node.items[..node.count])
    requires forall node: QueryNode :: node in ShapeNodes(before) && node.key == key ==>
      (node in ShapeNodes(after) <==> node.count > 0) &&
      RemovedFrom(old(node.items[..node.count]), node.items[..node.count], id)
    requires forall node: QueryNode :: node in ShapeNodes(after) ==>
      FramedAccumulatedAdd(after, node.key) == old(FramedAccumulatedAdd(before, node.key))
    ensures ShapeEntries(after) ==
      old(set entry: IndexEntry | entry in ShapeEntries(before) &&
        !(entry.key == key && entry.id == id))
    ensures ShapeIdsUnique(after)
  {
    forall node: QueryNode | node in ShapeNodes(after)
      ensures NodeEntries(after, node) ==
        (set entry: IndexEntry | entry in old(NodeEntries(before, node)) &&
          (node.key != key || entry.id != id))
      ensures forall i: nat :: i < node.count ==> node.items[i] in old(node.items[..node.count])
      ensures forall i: nat, j: nat :: i < j < node.count ==> node.items[i] != node.items[j]
    {
      assert forall i: nat, j: nat :: i < j < old(node.count) ==>
        old(node.items[i].id) != old(node.items[j].id);
      if node.key == key {
        NodeEntriesAfterRemove(before, after, node, id);
        RemovedBucketDistinct(old(node.items[..node.count]), node.items[..node.count], id);
      } else {
        NodeEntriesAreBucket(after, node);
        assert node.items[..node.count] == old(node.items[..node.count]);
      }
    }
    forall node: QueryNode | node in ShapeNodes(before) && node !in ShapeNodes(after)
      ensures forall entry: IndexEntry :: entry in old(NodeEntries(before, node)) ==>
        node.key == key && entry.id == id
    {
      assert node.key == key && node.count == 0;
      assert node.items[..node.count] == [];
      assert forall i: nat, j: nat :: i < j < old(node.count) ==>
        old(node.items[i].id) != old(node.items[j].id);
      RemovedBucketEntries(old(node.items[..node.count]), node.items[..node.count],
        node.key, old(FramedAccumulatedAdd(before, node.key)), id);
    }
    ShapeEntriesAfterRemove(before, after, key, id);
    ShapeIdsUniqueAfterRemoval(before, after);
  }

  twostate lemma ShapeEntriesAfterAdd(before: QueryShape, new after: QueryShape,
      new target: QueryNode, added: IndexEntry)
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> old(allocated(node))
    requires ShapeNodes(after) == ShapeNodes(before) + {target}
    requires target in ShapeNodes(after) && target.count > 0
    requires target in ShapeNodes(before) ==> target.count == old(target.count) + 1
    requires target !in ShapeNodes(before) ==> target.count == 1
    requires forall node: QueryNode :: node in ShapeNodes(before) && node != target ==>
      node.count == old(node.count)
    requires forall node: QueryNode, i: nat ::
      node in ShapeNodes(before) && i < old(node.count) ==>
        NodeEntry(after, node, i) == old(NodeEntry(before, node, i))
    requires NodeEntry(after, target, target.count - 1) == added
    requires old(ShapeIdsUnique(before))
    requires added.id !in old(EntryIdsOf(ShapeEntries(before)))
    ensures ShapeEntries(after) == old(ShapeEntries(before)) + {added}
    ensures ShapeIdsUnique(after)
  {
    forall entry: IndexEntry
      ensures entry in ShapeEntries(after) <==>
        entry in old(ShapeEntries(before)) + {added}
    {
      if entry in ShapeEntries(after) {
        var node: QueryNode, i: nat :| node in ShapeNodes(after) && i < node.count &&
          NodeEntry(after, node, i) == entry;
        if node == target && i == target.count - 1 {
          assert entry == added;
        } else {
          assert node in ShapeNodes(before) && i < old(node.count);
          assert entry == old(NodeEntry(before, node, i));
          assert entry in old(ShapeEntries(before));
        }
      }
      if entry in old(ShapeEntries(before)) {
        var node: QueryNode, i: nat :| node in ShapeNodes(before) && i < old(node.count) &&
          old(NodeEntry(before, node, i)) == entry;
        assert node in ShapeNodes(after) && i < node.count;
        assert entry == NodeEntry(after, node, i);
        assert entry in ShapeEntries(after);
      }
      if entry == added {
        assert entry in ShapeEntries(after);
      }
    }
    forall first: QueryNode, i: nat, second: QueryNode, j: nat |
        first in ShapeNodes(after) && second in ShapeNodes(after) &&
        i < first.count && j < second.count && first.items[i].id == second.items[j].id
      ensures first == second && i == j
    {
      if first == target && i == target.count - 1 {
        if second != target || j != target.count - 1 {
          assert second in ShapeNodes(before) && j < old(second.count);
          assert old(NodeEntry(before, second, j)) in old(ShapeEntries(before));
          assert old(NodeEntry(before, second, j)).id == added.id;
          assert added.id in old(EntryIdsOf(ShapeEntries(before)));
          assert false;
        }
      } else if second == target && j == target.count - 1 {
        assert first in ShapeNodes(before) && i < old(first.count);
        assert old(NodeEntry(before, first, i)) in old(ShapeEntries(before));
        assert old(NodeEntry(before, first, i)).id == added.id;
        assert added.id in old(EntryIdsOf(ShapeEntries(before)));
        assert false;
      } else {
        assert first in ShapeNodes(before) && i < old(first.count);
        assert second in ShapeNodes(before) && j < old(second.count);
        assert NodeEntry(after, first, i) == old(NodeEntry(before, first, i));
        assert NodeEntry(after, second, j) == old(NodeEntry(before, second, j));
        assert old(first.items[i].id) == old(second.items[j].id);
      }
    }
  }

  twostate lemma ShapeEntriesAfterShift(before: QueryShape, new after: QueryShape,
      key: int, delta: int)
    requires old(ShapeBucketsValid(before)) && ShapeBucketsValid(after)
    requires old(ShapeIdsUnique(before))
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> old(allocated(node))
    requires ShapeNodes(after) == ShapeNodes(before)
    requires forall node: QueryNode :: node in ShapeNodes(before) ==> node.count == old(node.count)
    requires forall node: QueryNode, i: nat ::
      node in ShapeNodes(before) && i < node.count ==>
        NodeEntry(after, node, i) == ShiftEntry(old(NodeEntry(before, node, i)), key, delta)
    ensures ShapeEntries(after) ==
      old(set entry: IndexEntry | entry in ShapeEntries(before) :: ShiftEntry(entry, key, delta))
    ensures ShapeIdsUnique(after)
  {
    forall entry: IndexEntry
      ensures entry in ShapeEntries(after) <==>
        entry in old(set item: IndexEntry | item in ShapeEntries(before) ::
          ShiftEntry(item, key, delta))
    {
      if entry in ShapeEntries(after) {
        var node: QueryNode, i: nat :| node in ShapeNodes(after) && i < node.count &&
          NodeEntry(after, node, i) == entry;
        assert old(NodeEntry(before, node, i)) in old(ShapeEntries(before));
        assert entry == ShiftEntry(old(NodeEntry(before, node, i)), key, delta);
      }
      if entry in old(set item: IndexEntry | item in ShapeEntries(before) ::
          ShiftEntry(item, key, delta)) {
        var item: IndexEntry :| item in old(ShapeEntries(before)) &&
          entry == ShiftEntry(item, key, delta);
        var node: QueryNode, i: nat :| node in ShapeNodes(before) && i < old(node.count) &&
          old(NodeEntry(before, node, i)) == item;
        assert entry == NodeEntry(after, node, i);
        assert entry in ShapeEntries(after);
      }
    }
    forall first: QueryNode, i: nat, second: QueryNode, j: nat |
        first in ShapeNodes(after) && second in ShapeNodes(after) &&
        i < first.count && j < second.count && first.items[i].id == second.items[j].id
      ensures first == second && i == j
    {
      assert NodeEntry(after, first, i) == ShiftEntry(old(NodeEntry(before, first, i)), key, delta);
      assert NodeEntry(after, second, j) == ShiftEntry(old(NodeEntry(before, second, j)), key, delta);
      assert old(first.items[i].id) == old(second.items[j].id);
      assert first == second && i == j;
    }
  }
}
