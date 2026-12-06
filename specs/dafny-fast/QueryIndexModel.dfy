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

  lemma ShapeMatchIdsAreEntries(shape: QueryShape, value: int, cutoff: int, id: int)
    requires ShapeValid(shape) && ShapeOrdered(shape) && ShapeBucketsValid(shape)
    ensures (id in ShapeMatchIds(shape, value, cutoff, 0)) <==>
      (exists entry: IndexEntry :: entry in ShapeEntries(shape) &&
        entry.id == id && EntryMatches(entry, value, cutoff))
  {
    TreeMatches(shape, 0, value, cutoff, id);
    TreeEntriesAreShapeEntries(shape);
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
