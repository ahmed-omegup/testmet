include "RangeQueries.dfy"
include "RetrievalWorker.dfy"
include "DocsIndex.dfy"
include "QueryIndex.dfy"

module FastEngine {
  import opened FastRangeQueries
  import opened FastIndexes
  import opened FastIndexSpec
  import opened FastRetrievalWorker
  import opened FastDocsIndex
  import opened FastQueryIndex

  datatype Retrieval = Retrieval(docId: int, score: int, queryId: int)
  datatype Eviction = Eviction(queryId: int, docId: int)
  datatype Result = Result(docId: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, matchedOld: seq<int>, matchedNew: seq<int>, evictions: seq<Eviction>, retrievals: seq<Retrieval>)
  datatype LoadedDocument = LoadedDocument(docId: int, score: int)
  datatype RetrievedDocument = RetrievedDocument(docId: int, score: int, queries: seq<int>)

  lemma FourOutside<T>(a: T, b: T, c: T, d: T, frame: set<T>)
    requires a !in frame && b !in frame && c !in frame && d !in frame
    ensures {a, b, c, d} * frame == {}
  {
  }

  ghost function SlotRange(length: nat): set<nat>
    ensures forall slot: nat :: slot in SlotRange(length) <==> slot < length
    decreases length
  {
    if length == 0 then {} else SlotRange(length - 1) + {length - 1}
  }

  lemma SlotRangeSize(length: nat)
    ensures |SlotRange(length)| == length
  {
    if length > 0 {
      SlotRangeSize(length - 1);
      assert SlotRange(length) == SlotRange(length - 1) + {length - 1};
    }
  }

  lemma FreeSlot(occupied: set<nat>, length: nat)
    requires occupied <= SlotRange(length)
    requires |occupied| < length
    ensures exists slot: nat :: slot < length && slot !in occupied
  {
    SlotRangeSize(length);
    assert occupied != SlotRange(length);
  }

  ghost predicate EmptyProbePath(slots: array<int>, start: nat, target: nat)
    requires start < slots.Length && target < slots.Length
    reads slots
  {
    forall before: nat :: (before < slots.Length &&
      (if target >= start then start <= before < target
       else start <= before || before < target)) ==> slots[before] != 0
  }

  method {:isolate_assertions} FindEmptySlot(slots: array<int>, start: nat) returns (target: nat)
    requires slots.Length > 0 && start < slots.Length
    requires exists free: nat :: free < slots.Length && slots[free] == 0
    ensures target < slots.Length && slots[target] == 0
    ensures EmptyProbePath(slots, start, target)
  {
    ghost var free: nat :| free < slots.Length && slots[free] == 0;
    target := start;
    while slots[target] != 0
      invariant target < slots.Length && free < slots.Length && slots[free] == 0
      invariant EmptyProbePath(slots, start, target)
      decreases if free >= target then free - target else slots.Length - target + free
    {
      target := (target + 1) % slots.Length;
    }
  }

  class Engine {
    var ranges: RangeQueries
    var retrievalWorker: RetrievalWorker
    var keys: array<int>
    var values: array<int>
    var slots: array<int>
    var documentCount: nat

    constructor {:isolate_assertions} (documentCapacity: nat, queryCapacity: nat)
      ensures this.slots.Length > 0
      ensures this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      ensures this.keys != this.values && this.keys != this.slots && this.values != this.slots
      ensures fresh(this.keys) && fresh(this.values) && fresh(this.slots)
      ensures this.documentCount == 0
      ensures this.TableValid()
      ensures this.ActiveSlots() == {}
      ensures forall slot: nat :: slot < this.slots.Length ==> this.slots[slot] == 0
      ensures this.ranges.IndexesReady()
      ensures this.ranges.docs.Entries() == []
      ensures this.ranges.queryIndex.Entries() == {} && this.ranges.RegistryValid()
      ensures this.TableIndexConsistent()
      ensures this.ranges.nextId == 1
      ensures this.ranges.nextId !in EntryIdsOf(this.ranges.queryIndex.Entries())
      ensures this.ranges.QueryObjects() == {}
      ensures fresh(this.ranges) && fresh(this.ranges.queries) &&
        fresh(this.ranges.docs.Repr) && fresh(this.ranges.queryIndex.Repr)
      ensures this.retrievalWorker.Valid()
      ensures this.retrievalWorker.pending.count == 0 && this.retrievalWorker.processing.count == 0
      ensures fresh(this.retrievalWorker) && fresh(this.retrievalWorker.pending) &&
        fresh(this.retrievalWorker.processing)
      ensures {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      ensures {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.queryIndex.Repr) == {}
    {
      var docs := new DocsTreapIndex();
      var queries := new QueryTreapIndex(queryCapacity);
      var ranges := new RangeQueries(docs, queries, queryCapacity);
      assert ranges.IndexesReady() && ranges.docs.Entries() == [];
      assert ranges.QueryObjects() == {};
      this.ranges := ranges;
      var worker := new RetrievalWorker();
      assert worker.Valid() && worker.pending.count == 0 && worker.processing.count == 0;
      this.retrievalWorker := worker;
      ghost var indexFrame := docs.Repr + queries.Repr;
      label BeforeArrays:
      this.keys := new int[2 * documentCapacity + 1];
      this.values := new int[2 * documentCapacity + 1];
      this.slots := new int[2 * documentCapacity + 1](i => 0);
      this.documentCount := 0;
      new;
      assert this.retrievalWorker == worker;
      assert worker.Valid() && worker.pending.count == 0 && worker.processing.count == 0;
      assert unchanged@BeforeArrays(indexFrame);
      assert this.keys !in indexFrame && this.values !in indexFrame && this.slots !in indexFrame;
      assert this !in indexFrame;
      assert this.ranges.docs.Repr + this.ranges.queryIndex.Repr == indexFrame;
      assert this.ranges.QueryObjects() == {};
      FourOutside<object>(this, this.keys, this.values, this.slots, indexFrame);
      assert {this, this.keys, this.values, this.slots} *
        (this.ranges.docs.Repr + this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {};
      assert this !in {this.ranges, this.ranges.queries};
      assert this.keys !in {this.ranges, this.ranges.queries};
      assert this.values !in {this.ranges, this.ranges.queries};
      assert this.slots !in {this.ranges, this.ranges.queries};
      assert {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.queryIndex.Repr) == {};
    }

    ghost predicate ProbePathClear(id: int, position: nat)
      requires this.slots.Length > 0 && position < this.slots.Length
      reads this, this.slots
    {
      var start := id % this.slots.Length;
      forall before: nat :: (before < this.slots.Length &&
        (if position >= start then start <= before < position
         else start <= before || before < position)) ==>
        this.slots[before] != 0
    }

    ghost predicate ProbeReachable(id: int)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length
      reads this, this.keys, this.slots
    {
      forall position: nat :: (position < this.slots.Length &&
        this.slots[position] == 1 && this.keys[position] == id) ==>
        this.ProbePathClear(id, position)
    }

    ghost predicate UniqueKeys()
      requires this.keys.Length == this.slots.Length
      reads this, this.keys, this.slots
    {
      forall first: nat, second: nat ::
        first < this.slots.Length && second < this.slots.Length &&
        first != second && this.slots[first] == 1 && this.slots[second] == 1 ==>
        this.keys[first] != this.keys[second]
    }

    ghost predicate ValidSlotStates()
      reads this, this.slots
    {
      forall slot: nat :: slot < this.slots.Length ==>
        this.slots[slot] == 0 || this.slots[slot] == 1 || this.slots[slot] == 2
    }

    ghost function ActiveSlots(): set<nat>
      reads this, this.slots
    {
      set position: nat | position < this.slots.Length && this.slots[position] == 1
    }

    ghost predicate Contains(id: int)
      requires this.keys.Length == this.slots.Length
      reads this, this.keys, this.slots
    {
      exists position: nat :: position < this.slots.Length &&
        this.slots[position] == 1 && this.keys[position] == id
    }

    ghost predicate HasValue(id: int, score: int)
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      reads this, this.keys, this.values, this.slots
    {
      exists position: nat :: position < this.slots.Length &&
        this.slots[position] == 1 && this.keys[position] == id && this.values[position] == score
    }

    ghost predicate TableIndexConsistent()
      reads this, this.keys, this.values, this.slots, this.ranges, this.ranges.docs,
        this.ranges.docs.Repr
    {
      this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length &&
      (forall id: int, score: int ::
        this.HasValue(id, score) <==> (score, id) in PairsOf(this.ranges.docs.Entries()))
    }

    lemma TableIndexConsistentExcludesAbsentId(id: int)
      requires this.TableValid()
      requires this.TableIndexConsistent()
      requires forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id
      ensures !this.Contains(id)
    {
      forall score: int
        ensures !this.HasValue(id, score)
      {
        assert (score, id) !in PairsOf(this.ranges.docs.Entries());
      }
      if this.Contains(id) {
        var position: nat :| position < this.slots.Length &&
          this.slots[position] == 1 && this.keys[position] == id;
        assert this.HasValue(id, this.values[position]);
        assert false;
      }
    }

    ghost predicate TableValid()
      reads this, this.keys, this.values, this.slots
    {
      this.slots.Length > 0 &&
      this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length &&
      this.keys != this.values && this.keys != this.slots && this.values != this.slots &&
      this.ValidSlotStates() && this.UniqueKeys() &&
      (forall id: int :: this.ProbeReachable(id)) &&
      this.documentCount == |this.ActiveSlots()|
    }

    method {:isolate_assertions} Find(id: int) returns (found: bool, slot: nat, reusable: bool)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length
      ensures 0 <= slot < this.slots.Length
      ensures found ==> reusable && this.slots[slot] == 1 && this.keys[slot] == id
      ensures !found && reusable ==> this.slots[slot] != 1
      ensures reusable ==> this.ProbePathClear(id, slot)
      ensures !reusable && this.ValidSlotStates() ==>
        forall position: nat :: position < this.slots.Length ==> this.slots[position] == 1
      ensures this.TableValid() && this.documentCount < this.slots.Length ==> reusable
      ensures !found && this.ProbeReachable(id) ==>
        forall position: nat :: position < this.slots.Length ==>
          this.slots[position] != 1 || this.keys[position] != id
    {
      if this.TableValid() && this.documentCount < this.slots.Length {
        assert this.ActiveSlots() <= SlotRange(this.slots.Length);
        FreeSlot(this.ActiveSlots(), this.slots.Length);
      }
      var remainder := id % this.slots.Length;
      var start := if remainder < 0 then remainder + this.slots.Length else remainder;
      var tombstone := -1;
      var index := start;
      while index < this.slots.Length
        invariant 0 <= start < this.slots.Length
        invariant start <= index <= this.slots.Length
        invariant tombstone == -1 || 0 <= tombstone < this.slots.Length
        invariant tombstone >= 0 ==> this.slots[tombstone] == 2
        invariant start == id % this.slots.Length
        invariant forall position: nat :: start <= position < index ==>
          this.slots[position] != 1 || this.keys[position] != id
        invariant forall position: nat :: start <= position < index ==> this.slots[position] != 0
        invariant tombstone == -1 ==> forall position: nat :: start <= position < index ==> this.slots[position] != 2
        invariant tombstone >= 0 ==> start <= tombstone < index
      {
        if this.slots[index] == 0 {
          found, reusable := false, true;
          slot := if tombstone >= 0 then tombstone else index;
          return;
        }
        if this.slots[index] == 1 && this.keys[index] == id {
          found, slot, reusable := true, index, true;
          return;
        }
        if this.slots[index] == 2 && tombstone < 0 { tombstone := index; }
        index := index + 1;
      }
      index := 0;
      while index < start
        invariant 0 <= index <= start < this.slots.Length
        invariant tombstone == -1 || 0 <= tombstone < this.slots.Length
        invariant tombstone >= 0 ==> this.slots[tombstone] == 2
        invariant start == id % this.slots.Length
        invariant forall position: nat :: start <= position < this.slots.Length ==>
          this.slots[position] != 1 || this.keys[position] != id
        invariant forall position: nat :: position < index ==>
          this.slots[position] != 1 || this.keys[position] != id
        invariant forall position: nat :: start <= position < this.slots.Length ==> this.slots[position] != 0
        invariant forall position: nat :: position < index ==> this.slots[position] != 0
        invariant tombstone == -1 ==> forall position: nat :: start <= position < this.slots.Length ==> this.slots[position] != 2
        invariant tombstone == -1 ==> forall position: nat :: position < index ==> this.slots[position] != 2
        invariant tombstone >= 0 ==> start <= tombstone || tombstone < index
      {
        if this.slots[index] == 0 {
          found, reusable := false, true;
          slot := if tombstone >= 0 then tombstone else index;
          return;
        }
        if this.slots[index] == 1 && this.keys[index] == id {
          found, slot, reusable := true, index, true;
          return;
        }
        if this.slots[index] == 2 && tombstone < 0 { tombstone := index; }
        index := index + 1;
      }
      found, slot, reusable := false, if tombstone >= 0 then tombstone else 0, tombstone >= 0;
    }

    method {:isolate_assertions} GrowStore()
      requires this.TableValid()
      modifies this`keys, this`values, this`slots
      ensures this.TableValid()
      ensures this.documentCount == old(this.documentCount)
      ensures this.slots.Length == 2 * old(this.slots.Length) + 1
      ensures fresh(this.keys) && fresh(this.values) && fresh(this.slots)
      ensures forall id: int, score: int :: this.HasValue(id, score) == old(this.HasValue(id, score))
      ensures forall id: int :: this.Contains(id) == old(this.Contains(id))
    {
      var keys := new int[2 * this.keys.Length + 1];
      var values := new int[keys.Length];
      var slots := new int[keys.Length](i => 0);
      ghost var occupied: set<nat> := {};
      ghost var processed: set<nat> := {};
      var index := 0;
      while index < this.slots.Length
        invariant 0 <= index <= this.slots.Length
        invariant this.TableValid()
        invariant this.keys == old(this.keys) && this.values == old(this.values) && this.slots == old(this.slots)
        invariant keys.Length == slots.Length && values.Length == slots.Length
        invariant slots.Length == 2 * this.slots.Length + 1
        invariant keys != values && keys != slots && values != slots
        invariant fresh(keys) && fresh(values) && fresh(slots)
        invariant occupied == (set i: nat | i < slots.Length && slots[i] == 1)
        invariant |occupied| <= index
        invariant processed == (set i: nat | i < index && this.slots[i] == 1)
        invariant |occupied| == |processed|
        invariant forall i: nat :: i < slots.Length ==> slots[i] == 0 || slots[i] == 1
        invariant forall i: nat, j: nat :: (i < slots.Length && j < slots.Length && i != j &&
          slots[i] == 1 && slots[j] == 1) ==> keys[i] != keys[j]
        invariant forall i: nat :: i < slots.Length && slots[i] == 1 ==>
          EmptyProbePath(slots, keys[i] % slots.Length, i)
        invariant forall i: nat :: i < slots.Length && slots[i] == 1 ==>
          exists source: nat :: source < index && this.slots[source] == 1 &&
            this.keys[source] == keys[i] && this.values[source] == values[i]
        invariant forall source: nat :: source < index && this.slots[source] == 1 ==>
          exists i: nat :: i < slots.Length && slots[i] == 1 &&
            this.keys[source] == keys[i] && this.values[source] == values[i]
      {
        if this.slots[index] == 1 {
          forall i: nat | i < slots.Length && slots[i] == 1
            ensures keys[i] != this.keys[index]
          {
            var source: nat :| source < index && this.slots[source] == 1 &&
              this.keys[source] == keys[i] && this.values[source] == values[i];
            assert source != index;
          }
          assert occupied <= SlotRange(slots.Length);
          FreeSlot(occupied, slots.Length);
          var remainder := this.keys[index] % slots.Length;
          var target := if remainder < 0 then remainder + slots.Length else remainder;
          target := FindEmptySlot(slots, target);
          label BeforeInsert:
          keys[target] := this.keys[index];
          values[target] := this.values[index];
          slots[target] := 1;
          occupied := occupied + {target};
          processed := processed + {index};
          forall source: nat | source <= index && this.slots[source] == 1
            ensures exists i: nat :: (i < slots.Length && slots[i] == 1 &&
              this.keys[source] == keys[i] && this.values[source] == values[i])
          {
            if source == index {
              assert slots[target] == 1 && keys[target] == this.keys[source] &&
                values[target] == this.values[source];
            } else {
              var i: nat :| i < slots.Length && old@BeforeInsert(slots[i]) == 1 &&
                this.keys[source] == old@BeforeInsert(keys[i]) &&
                this.values[source] == old@BeforeInsert(values[i]);
              assert i != target;
              assert slots[i] == 1 && keys[i] == this.keys[source] && values[i] == this.values[source];
            }
          }
        }
        index := index + 1;
      }
      assert processed == this.ActiveSlots();
      assert this.documentCount == |occupied|;
      forall id: int, score: int
        ensures (exists i: nat :: i < slots.Length && slots[i] == 1 && keys[i] == id && values[i] == score) <==>
          this.HasValue(id, score)
      {
        if exists i: nat :: i < slots.Length && slots[i] == 1 && keys[i] == id && values[i] == score {
          var i: nat :| i < slots.Length && slots[i] == 1 && keys[i] == id && values[i] == score;
          var source: nat :| source < index && this.slots[source] == 1 &&
            this.keys[source] == keys[i] && this.values[source] == values[i];
        }
        if this.HasValue(id, score) {
          var source: nat :| source < index && this.slots[source] == 1 &&
            this.keys[source] == id && this.values[source] == score;
          var i: nat :| i < slots.Length && slots[i] == 1 &&
            this.keys[source] == keys[i] && this.values[source] == values[i];
        }
      }
      this.keys, this.values, this.slots := keys, values, slots;
      assert this.ActiveSlots() == occupied;
      assert this.documentCount == |this.ActiveSlots()|;
    }

    method {:isolate_assertions} StoreAt(id: int, score: int, slot: nat)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires this.keys != this.values && this.keys != this.slots && this.values != this.slots
      requires slot < this.slots.Length
      requires this.slots[slot] != 1 && this.ProbePathClear(id, slot)
      modifies this`documentCount, this.keys, this.values, this.slots
      ensures slot < old(this.slots.Length)
      ensures this.keys == old(this.keys) && this.values == old(this.values) && this.slots == old(this.slots)
      ensures this.keys[slot] == id && this.values[slot] == score && this.slots[slot] == 1
      ensures this.documentCount == old(this.documentCount) + 1
      ensures this.ActiveSlots() == old(this.ActiveSlots()) + {slot}
      ensures forall other: nat :: other < this.slots.Length && other != slot ==>
        this.keys[other] == old(this.keys[other]) && this.values[other] == old(this.values[other]) && this.slots[other] == old(this.slots[other])
      ensures forall key: int :: old(this.ProbeReachable(key)) ==> this.ProbeReachable(key)
      ensures (old(this.UniqueKeys()) &&
        (forall other: nat :: other < this.slots.Length && old(this.slots[other]) == 1 ==> old(this.keys[other]) != id)) ==>
        this.UniqueKeys()
      ensures old(this.ValidSlotStates()) ==> this.ValidSlotStates()
      ensures (old(this.TableValid()) &&
        (forall other: nat :: other < this.slots.Length && old(this.slots[other]) == 1 ==> old(this.keys[other]) != id)) ==>
        this.TableValid()
      ensures this.HasValue(id, score)
      ensures forall key: int, value: int :: key != id ==> this.HasValue(key, value) == old(this.HasValue(key, value))
    {
      if this.slots[slot] != 1 { this.documentCount := this.documentCount + 1; }
      this.keys[slot] := id;
      this.values[slot] := score;
      this.slots[slot] := 1;
    }

    method {:isolate_assertions} UpdateValueAt(id: int, score: int, slot: nat)
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires slot < this.slots.Length && this.keys[slot] == id && this.slots[slot] == 1
      modifies this.values
      ensures this.values == old(this.values)
      ensures this.keys == old(this.keys) && this.slots == old(this.slots)
      ensures this.values[slot] == score
      ensures forall other: nat :: other < this.values.Length && other != slot ==>
        this.values[other] == old(this.values[other])
      ensures old(this.values != this.keys && this.values != this.slots) ==>
        (forall key: int :: old(this.ProbeReachable(key)) ==> this.ProbeReachable(key)) &&
        (old(this.UniqueKeys()) ==> this.UniqueKeys()) &&
        (old(this.ValidSlotStates()) ==> this.ValidSlotStates())
      ensures old(this.TableValid()) ==> this.TableValid()
      ensures old(this.TableValid()) ==> this.HasValue(id, score)
      ensures old(this.TableValid()) ==>
        forall key: int, value: int :: key != id ==> this.HasValue(key, value) == old(this.HasValue(key, value))
    {
      this.values[slot] := score;
    }

    method {:isolate_assertions} Put(id: int, score: int)
      requires this.TableValid()
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots
      ensures this.TableValid()
      ensures this.HasValue(id, score)
      ensures forall value: int :: this.HasValue(id, value) <==> value == score
      ensures forall key: int, value: int :: key != id ==> this.HasValue(key, value) == old(this.HasValue(key, value))
      ensures forall key: int :: key != id ==> this.Contains(key) == old(this.Contains(key))
      ensures this.documentCount == old(this.documentCount) + (if old(this.Contains(id)) then 0 else 1)
      ensures this.keys == old(this.keys) || fresh(this.keys)
      ensures this.values == old(this.values) || fresh(this.values)
      ensures this.slots == old(this.slots) || fresh(this.slots)
    {
      var found, slot, reusable := this.Find(id);
      if found {
        this.UpdateValueAt(id, score, slot);
        return;
      }
      assert !this.Contains(id);
      if !reusable || 2 * (this.documentCount + 1) > this.slots.Length {
        assert this.ActiveSlots() <= SlotRange(this.slots.Length);
        SlotRangeSize(this.slots.Length);
        assert SlotRange(this.slots.Length) == this.ActiveSlots() + (SlotRange(this.slots.Length) - this.ActiveSlots());
        assert this.ActiveSlots() !! (SlotRange(this.slots.Length) - this.ActiveSlots());
        assert |SlotRange(this.slots.Length)| == |this.ActiveSlots()| + |SlotRange(this.slots.Length) - this.ActiveSlots()|;
        assert |this.ActiveSlots()| <= |SlotRange(this.slots.Length)|;
        assert this.documentCount <= this.slots.Length;
        this.GrowStore();
        assert !this.Contains(id);
        assert this.documentCount < this.slots.Length;
        found, slot, reusable := this.Find(id);
      }
      assert !found && reusable;
      if found {
        this.UpdateValueAt(id, score, slot);
      } else if reusable {
        this.StoreAt(id, score, slot);
      }
      forall key: int | key != id
        ensures this.Contains(key) == old(this.Contains(key))
      {
        if this.Contains(key) {
          var position: nat :| position < this.slots.Length &&
            this.slots[position] == 1 && this.keys[position] == key;
          var value := this.values[position];
          assert this.HasValue(key, value);
          assert old(this.HasValue(key, value));
          assert old(this.Contains(key));
        }
        if old(this.Contains(key)) {
          var position: nat :| position < old(this.slots.Length) &&
            old(this.slots[position]) == 1 && old(this.keys[position]) == key;
          assert old(this.HasValue(key, this.values[position]));
          assert this.HasValue(key, old(this.values[position]));
          assert this.Contains(key);
        }
      }
    }

    method {:isolate_assertions} Delete(id: int) returns (removed: bool, removedSlot: nat)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      modifies this`documentCount, this.slots
      ensures removedSlot < old(this.slots.Length)
      ensures this.slots.Length == old(this.slots.Length)
      ensures this.keys == old(this.keys) && this.values == old(this.values)
      ensures forall slot: nat :: slot < this.slots.Length && slot != removedSlot ==> this.slots[slot] == old(this.slots[slot])
      ensures !removed ==> this.documentCount == old(this.documentCount)
      ensures this.ActiveSlots() == (if removed then old(this.ActiveSlots()) - {removedSlot} else old(this.ActiveSlots()))
      ensures old(this.TableValid()) ==>
        forall key: int :: key != id ==> this.Contains(key) == old(this.Contains(key))
      ensures old(this.TableValid()) && removed ==> old(this.documentCount) > 0 && this.documentCount + 1 == old(this.documentCount)
      ensures removed ==> (this.documentCount == old(this.documentCount) || this.documentCount + 1 == old(this.documentCount))
      ensures removed && old(this.documentCount) > 0 ==> this.documentCount + 1 == old(this.documentCount)
      ensures removed ==> old(this.slots[removedSlot]) == 1 && old(this.keys[removedSlot]) == id && this.slots[removedSlot] == 2
      ensures !removed && old(this.ProbeReachable(id)) ==>
        forall slot: nat :: slot < old(this.slots.Length) ==>
          old(this.slots[slot]) != 1 || old(this.keys[slot]) != id
      ensures old(this.keys != this.slots) ==>
        forall key: int :: old(this.ProbeReachable(key)) ==> this.ProbeReachable(key)
      ensures old(this.keys != this.slots && this.UniqueKeys()) ==> this.UniqueKeys()
      ensures old(this.ValidSlotStates()) ==> this.ValidSlotStates()
      ensures removed && old(this.keys != this.slots && this.UniqueKeys()) ==>
        forall slot: nat :: slot < this.slots.Length ==> this.slots[slot] != 1 || this.keys[slot] != id
      ensures old(this.TableValid()) ==> this.TableValid()
      ensures old(this.TableValid()) && removed ==> !this.Contains(id)
      ensures old(this.TableValid()) ==>
        forall key: int, value: int :: key != id ==> this.HasValue(key, value) == old(this.HasValue(key, value))
    {
      var found, slot, reusable := this.Find(id);
      removed, removedSlot := found, slot;
      if found {
        if this.TableValid() {
          assert slot in this.ActiveSlots();
          assert |this.ActiveSlots()| > 0;
        }
        this.slots[slot] := 2;
        if this.documentCount > 0 { this.documentCount := this.documentCount - 1; }
      }
    }

    method {:isolate_assertions} Lookup(id: int) returns (found: bool, score: int)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      ensures found ==> exists slot: nat :: slot < this.slots.Length && this.slots[slot] == 1 && this.keys[slot] == id && this.values[slot] == score
      ensures !found ==> score == 0
      ensures this.ProbeReachable(id) && !found ==>
        forall slot: nat :: slot < this.slots.Length ==> this.slots[slot] != 1 || this.keys[slot] != id
      ensures this.TableValid() ==> (found <==> this.Contains(id))
      ensures this.TableValid() && found ==> this.HasValue(id, score)
      ensures this.TableValid() && found ==>
        forall value: int :: this.HasValue(id, value) ==> value == score
    {
      var present, slot, reusable := this.Find(id);
      found := present;
      score := if present then this.values[slot] else 0;
    }

    method Seed(id: int, score: int)
      requires this.TableValid()
      requires this.ranges.docs.Valid()
      requires this.TableIndexConsistent()
      requires !this.Contains(id)
      requires forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id
      requires this !in this.ranges.docs.Repr && this.ranges !in this.ranges.docs.Repr
      requires this.keys !in this.ranges.docs.Repr && this.values !in this.ranges.docs.Repr &&
        this.slots !in this.ranges.docs.Repr
      modifies this`keys, this`values, this`slots, this`documentCount,
        this.keys, this.values, this.slots, this.ranges.docs.Repr
      ensures this.TableValid() && this.HasValue(id, score)
      ensures this.ranges.docs.Valid()
      ensures this.TableIndexConsistent()
      ensures PairsOf(this.ranges.docs.Entries()) ==
        PairsOf(old(this.ranges.docs.Entries())) + {(score, id)}
      ensures this.keys == old(this.keys) || fresh(this.keys)
      ensures this.values == old(this.values) || fresh(this.values)
      ensures this.slots == old(this.slots) || fresh(this.slots)
      ensures fresh(this.ranges.docs.Repr - old(this.ranges.docs.Repr))
      ensures this !in this.ranges.docs.Repr && this.ranges !in this.ranges.docs.Repr
      ensures this.keys !in this.ranges.docs.Repr && this.values !in this.ranges.docs.Repr &&
        this.slots !in this.ranges.docs.Repr
    {
      this.Put(id, score);
      this.ranges.SeedDocument(score, id);
    }

    method SeedExternal(id: int, score: int)
      requires this.ranges.docs.Valid()
      requires this.ranges !in this.ranges.docs.Repr
      requires this !in this.ranges.docs.Repr
      modifies this.ranges.docs.Repr
      ensures this.ranges.docs.Valid()
      ensures PairsOf(this.ranges.docs.Entries()) ==
        PairsOf(old(this.ranges.docs.Entries())) + {(score, id)}
      ensures fresh(this.ranges.docs.Repr - old(this.ranges.docs.Repr))
      ensures this.ranges !in this.ranges.docs.Repr
    {
      this.ranges.SeedDocument(score, id);
    }

    method {:isolate_assertions} AddQuery(minScore: int, maxScore: int, limit: nat) returns (id: nat, retrievals: seq<Retrieval>)
      requires this.TableValid()
      requires this.TableIndexConsistent()
      requires this.ranges.RegistryValid() && this.ranges.docs.Valid() && this.ranges.queryIndex.Valid()
      requires this.ranges.nextId !in EntryIdsOf(this.ranges.queryIndex.Entries())
      requires this.ranges !in this.ranges.docs.Repr && this.ranges !in this.ranges.queryIndex.Repr
      requires this.ranges.queries !in this.ranges.docs.Repr && this.ranges.queries !in this.ranges.queryIndex.Repr
      requires this.ranges.docs.Repr * this.ranges.queryIndex.Repr == {}
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this.ranges, this.ranges.queries, this.ranges.queryIndex.Repr
      ensures this.TableValid()
      ensures this.TableIndexConsistent()
      ensures {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      ensures old(this.ranges.IndexesReady()) ==> this.ranges.IndexesReady()
      ensures id == old(this.ranges.nextId)
      ensures this.ranges.docs.Entries() == old(this.ranges.docs.Entries())
      ensures fresh(this.ranges.queryIndex.Repr - old(this.ranges.queryIndex.Repr))
      ensures forall query: QueryInfo ::
        query in this.ranges.QueryObjects() ==>
          query in old(this.ranges.QueryObjects()) || fresh(query)
      ensures this.ranges.queryIndex.Entries() ==
        old(this.ranges.queryIndex.Entries()) +
          {IndexEntry(id, minScore, maxScore,
            EntriesBeforeRank(old(this.ranges.docs.Entries()), minScore, false, 0) + limit)}
      ensures id in EntryIdsOf(this.ranges.queryIndex.Entries())
      ensures |retrievals| == |TakeIds(RangeIds(old(this.ranges.docs.Entries()), minScore, maxScore), limit)|
      ensures forall i: nat :: i < |retrievals| ==>
        retrievals[i].queryId == id &&
        retrievals[i].docId == TakeIds(RangeIds(old(this.ranges.docs.Entries()), minScore, maxScore), limit)[i] &&
        this.HasValue(retrievals[i].docId, retrievals[i].score)
    {
      RangeIdsComeFromEntries(this.ranges.docs.Entries(), minScore, maxScore);
      TakeIdsComeFromSequence(RangeIds(this.ranges.docs.Entries(), minScore, maxScore), limit);
      forall doc: int |
        doc in TakeIds(RangeIds(this.ranges.docs.Entries(), minScore, maxScore), limit)
        ensures this.Contains(doc)
      {
        assert doc in RangeIds(this.ranges.docs.Entries(), minScore, maxScore);
        var pair: (int, int) :| pair in this.ranges.docs.Entries() && pair.1 == doc &&
          minScore <= pair.0 <= maxScore;
        assert (pair.0, doc) in PairsOf(this.ranges.docs.Entries());
        assert this.HasValue(doc, pair.0);
        var position: nat :| position < this.slots.Length && this.slots[position] == 1 &&
          this.keys[position] == doc && this.values[position] == pair.0;
        assert this.Contains(doc);
      }
      id := this.ranges.AddQuery(minScore, maxScore, limit);
      var docs := this.ranges.GetDocs(id);
      var output := new Retrieval[|docs|];
      var index := 0;
      while index < |docs|
        modifies output
        invariant 0 <= index <= |docs| == output.Length
        invariant this.TableValid()
        invariant docs == TakeIds(RangeIds(old(this.ranges.docs.Entries()), minScore, maxScore), limit)
        invariant forall doc: int :: doc in docs ==> this.Contains(doc)
        invariant forall i: nat :: i < index ==>
          output[i].queryId == id && output[i].docId == docs[i] &&
          this.HasValue(output[i].docId, output[i].score)
      {
        var found, score := this.Lookup(docs[index]);
        assert found;
        output[index] := Retrieval(docs[index], score, id);
        index := index + 1;
      }
      retrievals := output[..];
    }

    method RemoveQuery(id: nat)
      requires this.ranges.queryIndex.Valid()
      requires this !in this.ranges.queryIndex.Repr
      requires this.ranges !in this.ranges.queryIndex.Repr
      requires this.ranges.queries !in this.ranges.queryIndex.Repr
      modifies this.ranges.queries, this.ranges.queryIndex.Repr
      ensures this.ranges.queryIndex.Valid()
      ensures id >= this.ranges.queries.Length || old(this.ranges.queries[id]) == null ==>
        this.ranges.queryIndex.Entries() == old(this.ranges.queryIndex.Entries())
      ensures id < this.ranges.queries.Length && old(this.ranges.queries[id]) != null ==>
        this.ranges.queries[id] == null &&
        this.ranges.queryIndex.Entries() ==
          old(set entry: IndexEntry | entry in this.ranges.queryIndex.Entries() &&
            !(entry.id == id && entry.key == this.ranges.queries[id].minScore))
    {
      this.ranges.RemoveQuery(id);
    }

    method {:isolate_assertions} AddQueryDeferred(minScore: int, maxScore: int, limit: nat) returns (id: nat)
      requires this.ranges.RegistryValid() && this.ranges.docs.Valid() && this.ranges.queryIndex.Valid()
      requires this.ranges.nextId !in EntryIdsOf(this.ranges.queryIndex.Entries())
      requires this.ranges !in this.ranges.docs.Repr && this.ranges !in this.ranges.queryIndex.Repr
      requires this.ranges.queries !in this.ranges.docs.Repr && this.ranges.queries !in this.ranges.queryIndex.Repr
      requires this.ranges.docs.Repr * this.ranges.queryIndex.Repr == {}
      requires this.retrievalWorker.Valid() && !this.retrievalWorker.stopped && !this.retrievalWorker.exhausted
      requires this !in {this.ranges, this.ranges.queries} + this.ranges.docs.Repr + this.ranges.queryIndex.Repr
      requires this.retrievalWorker.Footprint() *
        ({this, this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
         this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this.ranges, this.ranges.queries, this.ranges.queryIndex.Repr
      modifies this.retrievalWorker.Footprint()
      ensures old(this.ranges.IndexesReady()) ==> this.ranges.IndexesReady()
      ensures id == old(this.ranges.nextId)
      ensures this.retrievalWorker == old(this.retrievalWorker) && this.retrievalWorker.Valid()
    {
      ghost var entryFootprint := this.retrievalWorker.Footprint();
      ghost var oldQueryObjects := this.ranges.QueryObjects();
      id := this.ranges.AddQuery(minScore, maxScore, limit);
      this.retrievalWorker.FootprintUnchanged();
      var docs := this.ranges.GetDocs(id);
      var queries := seq(|docs|, i => id);
      ghost var docFrame := this.ranges.docs.Repr;
      ghost var indexFrame := this.ranges.queryIndex.Repr;
      ghost var queryFrame := this.ranges.QueryObjects();
      assert forall o: object :: o in queryFrame ==> o !in entryFootprint;
      assert forall o: object :: o in docFrame + indexFrame ==> o !in entryFootprint;
      label AfterAdd:
      this.retrievalWorker.RegisterAll(docs, queries);
      assert unchanged@AfterAdd(docFrame);
      assert unchanged@AfterAdd(indexFrame);
      assert unchanged@AfterAdd(queryFrame);
      assert unchanged@AfterAdd(this.ranges, this.ranges.queries);
      assert old(this.ranges.IndexesReady()) ==> this.ranges.IndexesReady();
    }

    method {:isolate_assertions} ChangeDeferredCore(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, inMemory: bool) returns (result: Result)
      requires !inMemory || this.TableValid()
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires this.ranges.IndexesReady()
      requires hasOld ==> (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires inMemory && hasOld ==> this.HasValue(id, oldScore)
      requires inMemory && !hasOld ==> !this.Contains(id)
      requires !hasOld && hasNew ==>
        (forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id)
      requires hasOld && !(hasNew && oldScore == newScore) ==>
        this.ranges.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasNew && !(hasOld && oldScore == newScore) ==>
        (newScore, id) !in PairsOf(this.ranges.docs.Entries())
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      requires this.retrievalWorker.Valid() && !this.retrievalWorker.stopped && !this.retrievalWorker.exhausted
      requires this.retrievalWorker.Footprint() *
        ({this, this.keys, this.values, this.slots} + this.ranges.docs.Repr +
         this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots,
        this.ranges.docs.Repr, this.ranges.queryIndex.Repr, this.ranges.QueryObjects()
      modifies this.retrievalWorker.Footprint()
      ensures result.docId == id
      ensures result.hasOld == hasOld && result.oldScore == oldScore
      ensures result.hasNew == hasNew && result.newScore == newScore
      ensures result.retrievals == []
      ensures forall queryId: int :: queryId in result.matchedOld <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id))))
      ensures hasOld && hasNew && oldScore != newScore ==>
        (forall queryId: int :: queryId in result.matchedNew <==>
          exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
            entry.id == queryId &&
            EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
              EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id) -
                (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0))))
      ensures hasOld && hasNew && oldScore == newScore ==>
        result.matchedNew == result.matchedOld && result.evictions == [] && result.retrievals == []
      ensures this.retrievalWorker == old(this.retrievalWorker)
      ensures this.retrievalWorker.Valid()
      ensures this.ranges.IndexesReady()
      ensures !inMemory || this.TableValid()
      ensures !inMemory ==>
        this.keys == old(this.keys) && this.values == old(this.values) &&
        this.slots == old(this.slots) && this.documentCount == old(this.documentCount)
      ensures !inMemory ==>
        this.keys[..] == old(this.keys[..]) &&
        this.values[..] == old(this.values[..]) &&
        this.slots[..] == old(this.slots[..])
      ensures !inMemory ==> this.TableValid() == old(this.TableValid())
      ensures !inMemory ==> this.keys.Length == this.slots.Length &&
        this.values.Length == this.slots.Length
      ensures !inMemory ==> this.Contains(id) == old(this.Contains(id))
      ensures PairsOf(this.ranges.docs.Entries()) ==
        (if hasOld && hasNew && oldScore == newScore then PairsOf(old(this.ranges.docs.Entries()))
         else ((PairsOf(old(this.ranges.docs.Entries())) - (if hasOld then {(oldScore, id)} else {})) +
           (if hasNew then {(newScore, id)} else {})))
    {
      var change := this.ChangeCore(id, hasOld, oldScore, hasNew, newScore, inMemory);
      this.retrievalWorker.FootprintUnchanged();
      assert this.retrievalWorker.Footprint() *
        ({this, this.keys, this.values, this.slots} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {};
      var docs := seq(|change.retrievals|, i requires 0 <= i < |change.retrievals| => change.retrievals[i].docId);
      var queries := seq(|change.retrievals|, i requires 0 <= i < |change.retrievals| => change.retrievals[i].queryId);
      ghost var docFrame := this.ranges.docs.Repr;
      ghost var indexFrame := this.ranges.queryIndex.Repr;
      ghost var queryFrame := this.ranges.QueryObjects();
      label AfterChange:
      this.retrievalWorker.RegisterAndResolve(docs, queries, id);
      assert unchanged@AfterChange(this, this.keys, this.values, this.slots, this.ranges, this.ranges.queries,
        docFrame, indexFrame, queryFrame);
      assert this.ranges == old(this.ranges);
      assert this.ranges.IndexesReady();
      result := Result(change.docId, change.hasOld, change.oldScore, change.hasNew, change.newScore, change.matchedOld, change.matchedNew, change.evictions, []);
    }

    method ChangeDeferred(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result)
      requires this.TableValid()
      requires this.ranges.IndexesReady()
      requires hasOld ==> (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasOld ==> this.HasValue(id, oldScore)
      requires !hasOld ==> !this.Contains(id)
      requires !hasOld && hasNew ==>
        (forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id)
      requires hasOld && !(hasNew && oldScore == newScore) ==>
        this.ranges.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasNew && !(hasOld && oldScore == newScore) ==>
        (newScore, id) !in PairsOf(this.ranges.docs.Entries())
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      requires this.retrievalWorker.Valid() && !this.retrievalWorker.stopped && !this.retrievalWorker.exhausted
      requires this.retrievalWorker.Footprint() *
        ({this, this.keys, this.values, this.slots} + this.ranges.docs.Repr +
         this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots,
        this.ranges.docs.Repr, this.ranges.queryIndex.Repr, this.ranges.QueryObjects()
      modifies this.retrievalWorker.Footprint()
      ensures result.docId == id
      ensures result.retrievals == []
      ensures forall queryId: int :: queryId in result.matchedOld <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id))))
      ensures hasOld && hasNew && oldScore != newScore ==>
        (forall queryId: int :: queryId in result.matchedNew <==>
          exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
            entry.id == queryId &&
            EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
              EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id) -
                (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0))))
      ensures this.retrievalWorker == old(this.retrievalWorker) && this.retrievalWorker.Valid()
      ensures this.ranges.IndexesReady() && this.TableValid()
    {
      result := this.ChangeDeferredCore(id, hasOld, oldScore, hasNew, newScore, true);
    }

    method ChangeDeferredExternal(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result)
      requires this.ranges.IndexesReady()
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires hasOld ==> (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires !hasOld && hasNew ==>
        (forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id)
      requires hasOld && !(hasNew && oldScore == newScore) ==>
        this.ranges.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasNew && !(hasOld && oldScore == newScore) ==>
        (newScore, id) !in PairsOf(this.ranges.docs.Entries())
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      requires this.retrievalWorker.Valid() && !this.retrievalWorker.stopped && !this.retrievalWorker.exhausted
      requires this.retrievalWorker.Footprint() *
        ({this, this.keys, this.values, this.slots} + this.ranges.docs.Repr +
         this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots,
        this.ranges.docs.Repr, this.ranges.queryIndex.Repr, this.ranges.QueryObjects()
      modifies this.retrievalWorker.Footprint()
      ensures result.docId == id
      ensures result.retrievals == []
      ensures forall queryId: int :: queryId in result.matchedOld <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id))))
      ensures hasOld && hasNew && oldScore != newScore ==>
        (forall queryId: int :: queryId in result.matchedNew <==>
          exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
            entry.id == queryId &&
            EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
              EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id) -
                (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0))))
      ensures this.retrievalWorker == old(this.retrievalWorker) && this.retrievalWorker.Valid()
      ensures this.ranges.IndexesReady()
    {
      result := this.ChangeDeferredCore(id, hasOld, oldScore, hasNew, newScore, false);
    }

    method {:isolate_assertions} BeginRetrieval() returns (started: bool, batchNumber: nat, docs: seq<int>)
      requires this.retrievalWorker.Valid()
      modifies this.retrievalWorker
      ensures this.retrievalWorker.Valid()
      ensures batchNumber == this.retrievalWorker.processingNumber
      ensures started <==> (old(this.retrievalWorker.processing.count) == 0 &&
        old(this.retrievalWorker.pending.count) > 0 && !old(this.retrievalWorker.exhausted))
      ensures !started ==> (this.retrievalWorker.processing == old(this.retrievalWorker.processing) &&
        batchNumber == old(this.retrievalWorker.processingNumber))
      ensures started ==> this.retrievalWorker.processing == old(this.retrievalWorker.pending)
      ensures |docs| == this.retrievalWorker.processing.count
      ensures forall i: nat :: i < |docs| ==> docs[i] == this.retrievalWorker.processing.entries[i].docId
    {
      started := this.retrievalWorker.Begin();
      batchNumber := this.retrievalWorker.processingNumber;
      var batch := this.retrievalWorker.processing;
      var ids := new int[batch.count];
      var index := 0;
      while index < batch.count
        modifies ids
        invariant 0 <= index <= batch.count == ids.Length
        invariant this.retrievalWorker.Valid() && batch == this.retrievalWorker.processing
        invariant forall i: nat :: i < index ==> ids[i] == batch.entries[i].docId
      {
        ids[index] := batch.entries[index].docId;
        index := index + 1;
      }
      docs := ids[..];
    }

    method {:isolate_assertions} FinishRetrieval(loaded: seq<LoadedDocument>) returns (docs: seq<RetrievedDocument>)
      requires this.retrievalWorker.Valid()
      modifies this.retrievalWorker
      ensures this.retrievalWorker.Valid()
      ensures this.retrievalWorker.processing.count == 0 && this.retrievalWorker.processingNumber == 0
      ensures |docs| <= old(this.retrievalWorker.processing.count)
      ensures forall doc: RetrievedDocument :: doc in docs ==>
        exists i: nat, j: nat :: i < old(this.retrievalWorker.processing.count) && j < |loaded| &&
          doc.docId == old(this.retrievalWorker.processing.entries[i].docId) &&
          doc.queries == old(this.retrievalWorker.processing.entries[i].queries[..this.retrievalWorker.processing.entries[i].count]) &&
          doc.docId == loaded[j].docId && doc.score == loaded[j].score &&
          (forall earlier: nat :: earlier < j ==> loaded[earlier].docId != doc.docId)
      ensures forall i: nat :: (i < old(this.retrievalWorker.processing.count) &&
        (exists j: nat :: j < |loaded| && loaded[j].docId == old(this.retrievalWorker.processing.entries[i].docId))) ==>
        exists doc: RetrievedDocument :: doc in docs &&
          doc.docId == old(this.retrievalWorker.processing.entries[i].docId)
      ensures forall k: nat, l: nat :: k < l < |docs| ==> docs[k].docId != docs[l].docId
      ensures exists positions: seq<nat> :: (|positions| == |docs| &&
        (forall k: nat :: k < |docs| ==> (positions[k] < old(this.retrievalWorker.processing.count) &&
          docs[k].docId == old(this.retrievalWorker.processing.entries[positions[k]].docId))) &&
        (forall k: nat, l: nat :: k < l < |docs| ==> positions[k] < positions[l]))
    {
      var batch := this.retrievalWorker.processing;
      var output := new RetrievedDocument[batch.count];
      var used := 0;
      var index := 0;
      ghost var positions: seq<nat> := [];
      while index < batch.count
        modifies output
        invariant 0 <= used <= index <= batch.count == output.Length
        invariant this.retrievalWorker.Valid() && batch == this.retrievalWorker.processing
        invariant forall k: nat :: k < used ==>
          exists i: nat, j: nat :: i < index && j < |loaded| &&
            output[k].docId == batch.entries[i].docId &&
            output[k].queries == batch.entries[i].queries[..batch.entries[i].count] &&
            output[k].docId == loaded[j].docId && output[k].score == loaded[j].score &&
            (forall earlier: nat :: earlier < j ==> loaded[earlier].docId != output[k].docId)
        invariant forall i: nat :: (i < index &&
          (exists j: nat :: j < |loaded| && loaded[j].docId == batch.entries[i].docId)) ==>
            exists k: nat :: k < used && output[k].docId == batch.entries[i].docId
        invariant forall k: nat, l: nat :: k < l < used ==> output[k].docId != output[l].docId
        invariant |positions| == used
        invariant forall k: nat :: k < used ==>
          positions[k] < index && output[k].docId == batch.entries[positions[k]].docId
        invariant forall k: nat, l: nat :: k < l < used ==> positions[k] < positions[l]
      {
        var entry := batch.entries[index];
        var loadedIndex := 0;
        while loadedIndex < |loaded| && loaded[loadedIndex].docId != entry.docId
          invariant 0 <= loadedIndex <= |loaded|
          invariant forall j: nat :: j < loadedIndex ==> loaded[j].docId != entry.docId
        {
          loadedIndex := loadedIndex + 1;
        }
        if loadedIndex < |loaded| {
          label BeforeAppend:
          output[used] := RetrievedDocument(entry.docId, loaded[loadedIndex].score, entry.queries[..entry.count]);
          assert output[..used] == old@BeforeAppend(output[..used]);
          positions := positions + [index];
          used := used + 1;
        } else {
          assert forall j: nat :: j < |loaded| ==> loaded[j].docId != entry.docId;
        }
        index := index + 1;
      }
      docs := output[..used];
      forall k: nat | k < |docs|
        ensures positions[k] < old(this.retrievalWorker.processing.count) &&
          docs[k].docId == old(this.retrievalWorker.processing.entries[positions[k]].docId)
      {
        assert docs[k].docId == batch.entries[positions[k]].docId;
        assert batch == old(this.retrievalWorker.processing);
        assert batch.count == old(this.retrievalWorker.processing.count);
        assert batch.entries[positions[k]].docId == old(this.retrievalWorker.processing.entries[positions[k]].docId);
      }
      this.retrievalWorker.Finish();
      assert |positions| == |docs|;
      assert forall k: nat :: k < |docs| ==> (positions[k] < old(this.retrievalWorker.processing.count) &&
        docs[k].docId == old(this.retrievalWorker.processing.entries[positions[k]].docId));
      assert forall k: nat, l: nat :: k < l < |docs| ==> positions[k] < positions[l];
      assert exists indices: seq<nat> :: (|indices| == |docs| &&
        (forall k: nat :: k < |docs| ==> (indices[k] < old(this.retrievalWorker.processing.count) &&
          docs[k].docId == old(this.retrievalWorker.processing.entries[indices[k]].docId))) &&
        (forall k: nat, l: nat :: k < l < |docs| ==> indices[k] < indices[l]));
    }

    method {:isolate_assertions} Change(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result)
      requires this.TableValid()
      requires this.ranges.IndexesReady()
      requires this.TableIndexConsistent()
      requires hasOld ==> (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires !hasOld ==>
        (forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id)
      requires hasOld && !(hasNew && oldScore == newScore) ==>
        this.ranges.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasNew && !(hasOld && oldScore == newScore) ==>
        (newScore, id) !in PairsOf(this.ranges.docs.Entries())
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots,
        this.ranges.docs.Repr, this.ranges.queryIndex.Repr, this.ranges.QueryObjects()
      ensures result.docId == id
      ensures result.hasOld == hasOld && result.oldScore == oldScore
      ensures result.hasNew == hasNew && result.newScore == newScore
      ensures this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      ensures hasNew ==> this.HasValue(id, newScore)
      ensures forall otherId: int :: otherId != id ==>
        this.Contains(otherId) == old(this.Contains(otherId))
      ensures !hasOld ==> result.matchedOld == []
      ensures !hasNew ==> result.matchedNew == []
      ensures forall queryId: int :: queryId in result.matchedOld <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id))))
      ensures hasOld && hasNew && oldScore != newScore ==>
        (forall queryId: int :: queryId in result.matchedNew <==>
          exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
            entry.id == queryId &&
            EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
              EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id) -
                (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0))))
      ensures hasOld && hasNew && oldScore == newScore ==>
        result.matchedNew == result.matchedOld && result.evictions == [] && result.retrievals == []
      ensures this.ranges.IndexesReady()
      ensures this.TableValid()
      ensures this.TableIndexConsistent()
      ensures {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      ensures this.keys == old(this.keys) || fresh(this.keys)
      ensures this.values == old(this.values) || fresh(this.values)
      ensures this.slots == old(this.slots) || fresh(this.slots)
      ensures fresh(this.ranges.docs.Repr - old(this.ranges.docs.Repr))
      ensures fresh(this.ranges.queryIndex.Repr - old(this.ranges.queryIndex.Repr))
      ensures this.ranges.QueryObjects() == old(this.ranges.QueryObjects())
      ensures PairsOf(this.ranges.docs.Entries()) ==
        (if hasOld && hasNew && oldScore == newScore then PairsOf(old(this.ranges.docs.Entries()))
         else ((PairsOf(old(this.ranges.docs.Entries())) - (if hasOld then {(oldScore, id)} else {})) +
           (if hasNew then {(newScore, id)} else {})))
    {
      if !hasOld {
        this.TableIndexConsistentExcludesAbsentId(id);
      }
      result := this.ChangeCore(id, hasOld, oldScore, hasNew, newScore, false);
      ghost var docFrame := this.ranges.docs.Repr;
      ghost var indexFrame := this.ranges.queryIndex.Repr;
      ghost var queryFrame := this.ranges.QueryObjects();
      label BeforeTableSync:
      if hasNew {
        this.Put(id, newScore);
      } else if hasOld {
        var removed, removedSlot := this.Delete(id);
      }
      assert unchanged@BeforeTableSync(this.ranges, this.ranges.docs,
        this.ranges.queryIndex, this.ranges.queries, docFrame, indexFrame, queryFrame);
      assert this.ranges.IndexesReady();
      assert this.TableIndexConsistent() by {
        forall docId: int, score: int
          ensures this.HasValue(docId, score) <==>
            (score, docId) in PairsOf(this.ranges.docs.Entries())
        {
          if docId == id {
            if hasNew {
              assert this.HasValue(id, score) <==> score == newScore;
              assert (score, id) in PairsOf(this.ranges.docs.Entries()) <==> score == newScore;
            } else {
              assert !this.Contains(id);
              assert !this.HasValue(id, score);
              assert (score, id) !in PairsOf(this.ranges.docs.Entries());
            }
          } else {
            assert this.HasValue(docId, score) == old(this.HasValue(docId, score));
            assert ((score, docId) in PairsOf(this.ranges.docs.Entries())) ==
              ((score, docId) in PairsOf(old(this.ranges.docs.Entries())));
          }
        }
      }
      var scored := this.LoadRetrievalScores(result.retrievals);
      result := result.(retrievals := scored);
    }

    method {:isolate_assertions} LoadRetrievalScores(requests: seq<Retrieval>)
        returns (loaded: seq<Retrieval>)
      requires this.TableValid()
      ensures |loaded| <= |requests|
      ensures forall item: Retrieval :: item in loaded ==> (this.HasValue(item.docId, item.score) &&
        (exists request: Retrieval :: request in requests &&
          request.docId == item.docId && request.queryId == item.queryId))
    {
      var output := new Retrieval[|requests|];
      var count := 0;
      var index := 0;
      while index < |requests|
        invariant index <= |requests|
        invariant count <= index
        invariant forall item: Retrieval :: item in output[..count] ==> (this.HasValue(item.docId, item.score) &&
          (exists request: Retrieval :: request in requests[..index] &&
            request.docId == item.docId && request.queryId == item.queryId))
      {
        var request := requests[index];
        var found, score := this.Lookup(request.docId);
        if found {
          output[count] := Retrieval(request.docId, score, request.queryId);
          count := count + 1;
        }
        index := index + 1;
      }
      loaded := output[..count];
    }

    method {:isolate_assertions} ChangeCore(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, inMemory: bool) returns (result: Result)
      requires !inMemory || this.TableValid()
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires this.ranges.IndexesReady()
      requires hasOld ==> (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires inMemory && hasOld ==> this.HasValue(id, oldScore)
      requires inMemory && !hasOld ==> !this.Contains(id)
      requires !hasOld && hasNew ==>
        (forall pair: (int, int) :: pair in PairsOf(this.ranges.docs.Entries()) ==> pair.1 != id)
      requires hasOld && !(hasNew && oldScore == newScore) ==>
        this.ranges.UpdateReady(oldScore, id, true) &&
        (oldScore, id) in PairsOf(this.ranges.docs.Entries())
      requires hasNew && !(hasOld && oldScore == newScore) ==>
        (newScore, id) !in PairsOf(this.ranges.docs.Entries())
      requires {this, this.keys, this.values, this.slots} *
        ({this.ranges, this.ranges.queries} + this.ranges.docs.Repr +
          this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      modifies this`keys, this`values, this`slots, this`documentCount, this.keys, this.values, this.slots,
        this.ranges.docs.Repr, this.ranges.queryIndex.Repr, this.ranges.QueryObjects()
      ensures result.docId == id
      ensures result.hasOld == hasOld && result.oldScore == oldScore
      ensures result.hasNew == hasNew && result.newScore == newScore
      ensures !hasOld ==> result.matchedOld == []
      ensures !hasNew ==> result.matchedNew == []
      ensures this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      ensures inMemory && hasNew ==> this.HasValue(id, newScore)
      ensures forall queryId: int :: queryId in result.matchedOld <==>
        hasOld && (exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, oldScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), oldScore, true, id))))
      ensures !hasOld && hasNew ==> (forall queryId: int :: queryId in result.matchedNew <==>
        exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
          entry.id == queryId &&
          EntryMatches(entry, newScore, EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id))))
      ensures hasOld && hasNew && oldScore != newScore ==>
        (forall queryId: int :: queryId in result.matchedNew <==>
          exists entry: IndexEntry :: (entry in old(this.ranges.queryIndex.Entries()) &&
            entry.id == queryId && EntryMatches(ShiftEntry(entry, oldScore, -1), newScore,
              EntriesBeforeRank(old(this.ranges.docs.Entries()), newScore, true, id) -
                (if EntryBeforeRank((oldScore, id), newScore, true, id) then 1 else 0))))
      ensures hasOld && hasNew && oldScore == newScore ==>
        result.matchedNew == result.matchedOld && result.evictions == [] && result.retrievals == []
      ensures this.retrievalWorker == old(this.retrievalWorker)
      ensures this.ranges.IndexesReady()
      ensures !inMemory || this.TableValid()
      ensures !inMemory ==>
        this.keys == old(this.keys) && this.values == old(this.values) &&
        this.slots == old(this.slots) && this.documentCount == old(this.documentCount)
      ensures !inMemory ==>
        this.keys[..] == old(this.keys[..]) &&
        this.values[..] == old(this.values[..]) &&
        this.slots[..] == old(this.slots[..])
      ensures !inMemory ==> this.TableValid() == old(this.TableValid())
      ensures !inMemory ==> this.keys.Length == this.slots.Length &&
        this.values.Length == this.slots.Length
      ensures !inMemory ==> this.Contains(id) == old(this.Contains(id))
      ensures {this, this.keys, this.values, this.slots} *
        (this.ranges.docs.Repr + this.ranges.queryIndex.Repr + this.ranges.QueryObjects()) == {}
      ensures this.keys == old(this.keys) || fresh(this.keys)
      ensures this.values == old(this.values) || fresh(this.values)
      ensures this.slots == old(this.slots) || fresh(this.slots)
      ensures fresh(this.ranges.docs.Repr - old(this.ranges.docs.Repr))
      ensures fresh(this.ranges.queryIndex.Repr - old(this.ranges.queryIndex.Repr))
      ensures this.ranges.QueryObjects() == old(this.ranges.QueryObjects())
      ensures PairsOf(this.ranges.docs.Entries()) ==
        (if hasOld && hasNew && oldScore == newScore then PairsOf(old(this.ranges.docs.Entries()))
         else ((PairsOf(old(this.ranges.docs.Entries())) - (if hasOld then {(oldScore, id)} else {})) +
           (if hasNew then {(newScore, id)} else {})))
    {
      ghost var docFrame := this.ranges.docs.Repr;
      ghost var indexFrame := this.ranges.queryIndex.Repr;
      ghost var queryFrame := this.ranges.QueryObjects();
      ghost var beforeDocs := this.ranges.docs.Entries();
      forall obj: object | obj in docFrame + indexFrame + queryFrame
        ensures obj != this && obj != this.keys && obj != this.values && obj != this.slots
      {
        if obj == this || obj == this.keys || obj == this.values || obj == this.slots {
          assert obj in {this, this.keys, this.values, this.slots} *
            (docFrame + indexFrame + queryFrame);
          assert false;
        }
      }
      label BeforeTable:
      if inMemory {
        if hasNew { this.Put(id, newScore); } else { var removed, removedSlot := this.Delete(id); }
      }
      assert unchanged@BeforeTable(this.ranges, this.ranges.queries, docFrame, indexFrame, queryFrame);
      assert this.ranges.IndexesReady();
      assert this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length;
      assert inMemory ==> this.TableValid();
      assert inMemory && hasNew ==> this.HasValue(id, newScore);
      assert this.keys == old(this.keys) || fresh(this.keys);
      assert this.values == old(this.values) || fresh(this.values);
      assert this.slots == old(this.slots) || fresh(this.slots);
      if hasOld && hasNew && oldScore == newScore {
        var covering := this.ranges.Covering(oldScore, id);
        result := Result(id, hasOld, oldScore, hasNew, newScore, covering, covering, [], []);
        return;
      }
      var oldMatches: seq<int> := [];
      var newMatches: seq<int> := [];
      var blocked: seq<int> := [];
      label BeforeIndexChange:
      oldMatches, newMatches, blocked :=
        this.ranges.ChangeDocuments(id, hasOld, oldScore, hasNew, newScore);
      assert unchanged@BeforeIndexChange(this, this.keys, this.values, this.slots);
      assert inMemory && hasNew ==> this.HasValue(id, newScore);
      assert this.keys == old(this.keys) || fresh(this.keys);
      assert this.values == old(this.values) || fresh(this.values);
      assert this.slots == old(this.slots) || fresh(this.slots);

      assert this.ranges.IndexesReady();
      assert inMemory ==> this.TableValid();
      assert this.ranges.QueryObjects() == queryFrame;
      assert fresh(this.ranges.docs.Repr - docFrame);
      assert fresh(this.ranges.queryIndex.Repr - indexFrame);
      assert PairsOf(this.ranges.docs.Entries()) ==
        (PairsOf(beforeDocs) - (if hasOld then {(oldScore, id)} else {})) +
          (if hasNew then {(newScore, id)} else {});
      ghost var changedDocFrame := this.ranges.docs.Repr;
      ghost var changedIndexFrame := this.ranges.queryIndex.Repr;
      label AfterIndex:
      var retrieved := this.RefillChanges(oldMatches, newMatches, inMemory);
      assert unchanged@AfterIndex(this, this.keys, this.values, this.slots,
        this.ranges, this.ranges.queries, changedDocFrame, changedIndexFrame);
      assert inMemory && hasNew ==> this.HasValue(id, newScore);
      assert this.keys == old(this.keys) || fresh(this.keys);
      assert this.values == old(this.values) || fresh(this.values);
      assert this.slots == old(this.slots) || fresh(this.slots);
      assert this.retrievalWorker == old(this.retrievalWorker);

      var evictions := new Eviction[|blocked|];
      var evictionCount := 0;
      var index := 0;
      while index < |blocked|
        modifies evictions
        invariant index <= |blocked|
        invariant evictionCount <= index
        invariant this.ranges.docs.Valid()
      {
        var queryId := blocked[index];
        if queryId >= 0 && !(queryId in oldMatches) {
          var found, evicted := this.ranges.PickOverflowDoc(queryId as nat);
          if found {
            evictions[evictionCount] := Eviction(queryId, evicted);
            evictionCount := evictionCount + 1;
          }
        }
        index := index + 1;
      }
      result := Result(id, hasOld, oldScore, hasNew, newScore, oldMatches, newMatches,
        evictions[..evictionCount], retrieved);
    }

    method {:isolate_assertions} RefillChanges(oldMatches: seq<int>, newMatches: seq<int>, inMemory: bool)
        returns (retrieved: seq<Retrieval>)
      requires this.ranges.IndexesReady()
      requires this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      requires inMemory ==> this.TableValid()
      requires {this, this.keys, this.values, this.slots, this.ranges, this.ranges.queries} *
        this.ranges.QueryObjects() == {}
      modifies this.ranges.QueryObjects()
      ensures this.ranges.IndexesReady()
    {
      ghost var changedDocFrame := this.ranges.docs.Repr;
      ghost var changedIndexFrame := this.ranges.queryIndex.Repr;
      label AfterIndex:
      var retrievals := new Retrieval[|oldMatches|];
      var retrievalCount := 0;
      var index := 0;
      forall query: QueryInfo | query in this.ranges.QueryObjects()
        ensures query !in this.ranges.docs.Repr && query !in this.ranges.queryIndex.Repr
      {
        if query in this.ranges.docs.Repr {
          assert query in this.ranges.QueryObjects() * this.ranges.docs.Repr;
          assert false;
        }
        if query in this.ranges.queryIndex.Repr {
          assert query in this.ranges.QueryObjects() * this.ranges.queryIndex.Repr;
          assert false;
        }
      }
      while index < |oldMatches|
        modifies retrievals, this.ranges.QueryObjects()
        invariant index <= |oldMatches|
        invariant retrievalCount <= index
        invariant unchanged@AfterIndex(this, this.keys, this.values, this.slots,
          this.ranges, this.ranges.queries, changedDocFrame, changedIndexFrame)
        invariant inMemory ==> this.TableValid()
        invariant this.ranges.docs.Valid()
        invariant this.ranges.IndexesReady()
        invariant forall query: QueryInfo :: query in this.ranges.QueryObjects() ==>
          query !in this.ranges.docs.Repr
      {
        var queryId := oldMatches[index];
        if queryId >= 0 && !(queryId in newMatches) {
          if queryId < this.ranges.queries.Length && this.ranges.queries[queryId] != null {
            assert this.ranges.queries[queryId] in this.ranges.QueryObjects();
          }
          label BeforeRefill:
          var hasReplacement, replacement := this.ranges.FillGap(queryId as nat);
          assert unchanged@BeforeRefill(this, this.keys, this.values, this.slots);
          if hasReplacement {
            var found, score := true, 0;
            if inMemory { found, score := this.Lookup(replacement); }
            if found {
              retrievals[retrievalCount] := Retrieval(replacement, score, queryId);
              retrievalCount := retrievalCount + 1;
            }
          }
        }
        index := index + 1;
      }

      retrieved := retrievals[..retrievalCount];
    }
  }
}