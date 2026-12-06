include "QueryIndexModel.dfy"

module FastQueryIndex {
  import opened FastIndexes
  import opened FastQueryNodes
  import opened FastQueryShapes
  import opened FastQueriesTreap
  import opened FastQueryIndexModel

  class QueryTreapIndex extends QueryIndex {
    const owned: OwnedQueriesTreap
    ghost var model: set<IndexEntry>

    ghost function Entries(): set<IndexEntry>
      reads this, Repr
    {
      model
    }

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && IdsUnique(Entries())
    {
      this in Repr && owned in Repr && owned.tree in Repr &&
      ShapeNodes(owned.shape) <= Repr &&
      Repr == {this, owned, owned.tree, owned.tree.scratch} +
        ShapeNodes(owned.shape) + ShapeArrays(owned.shape) &&
      owned.Valid() && ShapeIdsUnique(owned.shape) &&
      model == ShapeEntries(owned.shape) && IdsUnique(model)
    }

    constructor(capacity: nat)
      ensures Valid() && fresh(Repr) && Entries() == {}
    {
      var created := new OwnedQueriesTreap(capacity);
      owned := created;
      model := {};
      Repr := {this, created, created.tree, created.tree.scratch};
      new;
    }

    ghost method Refresh()
      requires owned.Valid() && ShapeIdsUnique(owned.shape)
      modifies this
      ensures Valid()
      ensures Repr == {this, owned, owned.tree, owned.tree.scratch} +
        ShapeNodes(owned.shape) + ShapeArrays(owned.shape)
      ensures Entries() == ShapeEntries(owned.shape)
    {
      ShapeIdsUniqueImpliesEntriesUnique(owned.shape);
      Repr := {this, owned, owned.tree, owned.tree.scratch} +
        ShapeNodes(owned.shape) + ShapeArrays(owned.shape);
      model := ShapeEntries(owned.shape);
    }

    method {:isolate_assertions} Add(key: int, id: int, effective: int, maxCap: int)
      requires Valid()
      requires id !in EntryIdsOf(Entries())
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr))
      ensures Entries() == old(Entries()) + {IndexEntry(id, key, maxCap, effective)}
    {
      ghost var before := owned.shape;
      forall node: QueryNode | node in ShapeNodes(before)
        ensures FramedAccumulatedAdd(before, node.key) == ShapeAccumulatedAdd(before, node.key)
      {
        FramedAccumulatedAddEquals(before, node.key);
      }
      label BeforeAdd:
      var target := owned.Add(key, id, effective, maxCap);
      forall node: QueryNode | node in ShapeNodes(owned.shape)
        ensures FramedAccumulatedAdd(owned.shape, node.key) ==
          ShapeAccumulatedAdd(owned.shape, node.key)
      {
        FramedAccumulatedAddEquals(owned.shape, node.key);
      }
      ShapeEntriesAfterAdd@BeforeAdd(before, owned.shape, target,
        IndexEntry(id, key, maxCap, effective));
      Refresh();
    }

    method {:isolate_assertions} Remove(key: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures Entries() == old(set entry | entry in Entries() && !(entry.id == id && entry.key == key))
    {
      ghost var before := owned.shape;
      forall node: QueryNode | node in ShapeNodes(before)
        ensures FramedAccumulatedAdd(before, node.key) == ShapeAccumulatedAdd(before, node.key)
        ensures NodeEntries(before, node) ==
          BucketEntries(node.key, node.items[..node.count], FramedAccumulatedAdd(before, node.key))
      {
        FramedAccumulatedAddEquals(before, node.key);
        NodeEntriesAreBucket(before, node);
      }
      label BeforeRemove:
      owned.Remove(key, id);
      forall node: QueryNode | node in ShapeNodes(owned.shape)
        ensures FramedAccumulatedAdd(owned.shape, node.key) ==
          ShapeAccumulatedAdd(owned.shape, node.key)
      {
        FramedAccumulatedAddEquals(owned.shape, node.key);
      }
      ShapeRemovalPreservesModel@BeforeRemove(before, owned.shape, key, id);
      Refresh();
    }

    method {:isolate_assertions} RangeAddKeysGreaterThan(key: int, delta: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures Entries() == old(set entry | entry in Entries() :: ShiftEntry(entry, key, delta))
    {
      ghost var before := owned.shape;
      forall node: QueryNode | node in ShapeNodes(before)
        ensures FramedAccumulatedAdd(before, node.key) == ShapeAccumulatedAdd(before, node.key)
      {
        FramedAccumulatedAddEquals(before, node.key);
      }
      label BeforeShift:
      owned.RangeAddKeysGreaterThan(key, delta);
      forall node: QueryNode | node in ShapeNodes(owned.shape)
        ensures FramedAccumulatedAdd(owned.shape, node.key) ==
          ShapeAccumulatedAdd(owned.shape, node.key)
      {
        FramedAccumulatedAddEquals(owned.shape, node.key);
      }
      ShapeEntriesAfterShift@BeforeShift(before, owned.shape, key, delta);
      Refresh();
    }

    method CollectForValue(value: int, cutoff: int) returns (ids: seq<int>)
      requires Valid()
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr)) && Entries() == old(Entries())
      ensures forall id: int :: id in ids <==>
        exists entry :: entry in Entries() && entry.id == id && EntryMatches(entry, value, cutoff)
      ensures forall i: nat, j: nat :: i < j < |ids| ==> ids[i] != ids[j]
    {
      ShapeMatchIdsDistinct(owned.shape, 0, value, cutoff);
      forall id: int
        ensures id in ShapeMatchIds(owned.shape, value, cutoff, 0) <==>
          exists entry :: entry in model && entry.id == id && EntryMatches(entry, value, cutoff)
      {
        ShapeMatchIdsAreEntries(owned.shape, value, cutoff, id);
      }
      ids := owned.CollectForValue(value, cutoff);
      Refresh();
    }
  }
}
