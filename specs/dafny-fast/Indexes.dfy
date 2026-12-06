include "treaps/IndexSpec.dfy"

// Implementation-independent contracts for the range-query indexes.
module FastIndexes {
  import opened FastIndexSpec

  datatype IndexEntry = IndexEntry(id: int, key: int, maxCap: int, score: int)

  ghost predicate EntryMatches(entry: IndexEntry, value: int, cutoff: int) {
    entry.key <= value && entry.maxCap >= value && entry.score > cutoff
  }

  ghost function ShiftEntry(entry: IndexEntry, key: int, delta: int): IndexEntry {
    if key < entry.key then IndexEntry(entry.id, entry.key, entry.maxCap, entry.score + delta)
    else entry
  }

  lemma ShiftedMatches(entries: set<IndexEntry>, shifted: set<IndexEntry>, key: int, delta: int,
      value: int, cutoff: int, ids: seq<int>)
    requires shifted == (set entry: IndexEntry | entry in entries :: ShiftEntry(entry, key, delta))
    requires forall id: int :: id in ids <==>
      exists entry: IndexEntry :: (entry in shifted && entry.id == id && EntryMatches(entry, value, cutoff))
    ensures forall id: int :: id in ids <==>
      exists entry: IndexEntry :: (entry in entries && entry.id == id &&
        EntryMatches(ShiftEntry(entry, key, delta), value, cutoff))
  {
    forall id: int
      ensures id in ids <==>
        exists entry: IndexEntry :: (entry in entries && entry.id == id &&
          EntryMatches(ShiftEntry(entry, key, delta), value, cutoff))
    {
      if id in ids {
        var shiftedEntry: IndexEntry :| shiftedEntry in shifted && shiftedEntry.id == id &&
          EntryMatches(shiftedEntry, value, cutoff);
        var entry: IndexEntry :| entry in entries && ShiftEntry(entry, key, delta) == shiftedEntry;
      } else if exists entry: IndexEntry :: (entry in entries && entry.id == id &&
        EntryMatches(ShiftEntry(entry, key, delta), value, cutoff)) {
        var entry: IndexEntry :| entry in entries && entry.id == id &&
          EntryMatches(ShiftEntry(entry, key, delta), value, cutoff);
        assert ShiftEntry(entry, key, delta) in shifted;
      }
    }
  }

  ghost predicate IdsUnique(entries: set<IndexEntry>) {
    forall first, second :: first in entries && second in entries && first.id == second.id ==>
      first == second
  }

  ghost function EntryIdsOf(entries: set<IndexEntry>): set<int> {
    set entry | entry in entries :: entry.id
  }

  ghost function PairsOf(entries: seq<(int, int)>): set<(int, int)> {
    set pair | pair in entries
  }

  // A sorted collection of distinct (score, id) pairs.
  trait {:termination false} DocIndex {
    ghost var Repr: set<object>

    ghost function Entries(): seq<(int, int)>
      reads this, Repr

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && EntriesSorted(Entries())

    method Add(score: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr))
      ensures PairsOf(Entries()) == PairsOf(old(Entries())) + {(score, id)}

    method Remove(score: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures PairsOf(Entries()) == PairsOf(old(Entries())) - {(score, id)}

    method Rank(score: int, hasId: bool, id: int) returns (rank: nat)
      requires Valid()
      ensures rank == EntriesBeforeRank(Entries(), score, hasId, id)

    method CountAtMost(score: int) returns (count: nat)
      requires Valid()
      ensures count == EntriesAtMost(Entries(), score)

    method CollectRange(minScore: int, maxScore: int, limit: nat) returns (ids: seq<int>)
      requires Valid()
      ensures ids == TakeIds(RangeIds(Entries(), minScore, maxScore), limit)
      ensures |ids| <= limit

    method GetAtRank(rank: nat) returns (found: bool, score: int, id: int)
      requires Valid()
      ensures found <==> rank < |Entries()|
      ensures found ==> Entries()[rank] == (score, id)
  }

  // A set of query entries (id, key, maxCap, score) with id-unique membership.
  trait {:termination false} QueryIndex {
    ghost var Repr: set<object>

    ghost function Entries(): set<IndexEntry>
      reads this, Repr

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && IdsUnique(Entries())

    method Add(key: int, id: int, effective: int, maxCap: int)
      requires Valid()
      requires id !in EntryIdsOf(Entries())
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr))
      ensures Entries() == old(Entries()) + {IndexEntry(id, key, maxCap, effective)}

    method Remove(key: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures Entries() == old(set entry | entry in Entries() && !(entry.id == id && entry.key == key))

    method RangeAddKeysGreaterThan(key: int, delta: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures Entries() == old(set entry | entry in Entries() :: ShiftEntry(entry, key, delta))

    method CollectForValue(value: int, cutoff: int) returns (ids: seq<int>)
      requires Valid()
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr)) && Entries() == old(Entries())
      ensures forall id: int :: id in ids <==>
        exists entry :: entry in Entries() && entry.id == id && EntryMatches(entry, value, cutoff)
      ensures forall i: nat, j: nat :: i < j < |ids| ==> ids[i] != ids[j]
  }
}
