include "RangeQueries.dfy"
include "RetrievalWorker.dfy"

module FastEngine {
  import opened FastRangeQueries
  import opened FastRetrievalWorker

  datatype Retrieval = Retrieval(docId: int, score: int, queryId: int)
  datatype Eviction = Eviction(queryId: int, docId: int)
  datatype Result = Result(docId: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, matchedOld: seq<int>, matchedNew: seq<int>, evictions: seq<Eviction>, retrievals: seq<Retrieval>)
  datatype LoadedDocument = LoadedDocument(docId: int, score: int)
  datatype RetrievedDocument = RetrievedDocument(docId: int, score: int, queries: seq<int>)

  ghost function SlotRange(length: nat): set<nat>
  {
    set slot: nat | slot < length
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

  class Engine {
    var ranges: RangeQueries
    var retrievalWorker: RetrievalWorker
    var keys: array<int>
    var values: array<int>
    var slots: array<int>
    var documentCount: nat

    constructor(documentCapacity: nat, queryCapacity: nat)
      ensures this.slots.Length > 0
      ensures this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      ensures this.keys != this.values && this.keys != this.slots && this.values != this.slots
      ensures fresh(this.keys) && fresh(this.values) && fresh(this.slots)
      ensures this.documentCount == 0
      ensures this.TableValid()
      ensures this.ActiveSlots() == {}
      ensures forall slot: nat :: slot < this.slots.Length ==> this.slots[slot] == 0
    {
      this.ranges := new RangeQueries(queryCapacity);
      this.retrievalWorker := new RetrievalWorker();
      this.keys := new int[2 * documentCapacity + 1];
      this.values := new int[2 * documentCapacity + 1];
      this.slots := new int[2 * documentCapacity + 1](i => 0);
      this.documentCount := 0;
    }

    ghost predicate ProbePathClear(id: int, position: nat)
      requires this.slots.Length > 0 && position < this.slots.Length
      reads this, this.slots
    {
      var start := id % this.slots.Length;
      forall before: nat :: before < this.slots.Length &&
        (if position >= start then start <= before < position
         else start <= before || before < position) ==>
        this.slots[before] != 0
    }

    ghost predicate ProbeReachable(id: int)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length
      reads this, this.keys, this.slots
    {
      forall position: nat :: position < this.slots.Length &&
        this.slots[position] == 1 && this.keys[position] == id ==>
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

    method {:verify false} GrowStore() {
      var keys := new int[2 * this.keys.Length + 1];
      var values := new int[keys.Length];
      var slots := new int[keys.Length];
      var index := 0;
      while index < this.slots.Length {
        if this.slots[index] == 1 {
          var remainder := this.keys[index] % slots.Length;
          var target := if remainder < 0 then remainder + slots.Length else remainder;
          while slots[target] != 0
            invariant 0 <= target < slots.Length
          {
            target := (target + 1) % slots.Length;
          }
          keys[target] := this.keys[index];
          values[target] := this.values[index];
          slots[target] := 1;
        }
        index := index + 1;
      }
      this.keys, this.values, this.slots := keys, values, slots;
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
      ensures old(this.UniqueKeys()) &&
        (forall other: nat :: other < this.slots.Length && old(this.slots[other]) == 1 ==> old(this.keys[other]) != id) ==>
        this.UniqueKeys()
      ensures old(this.ValidSlotStates()) ==> this.ValidSlotStates()
      ensures old(this.TableValid()) &&
        (forall other: nat :: other < this.slots.Length && old(this.slots[other]) == 1 ==> old(this.keys[other]) != id) ==>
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

    method {:verify false} Put(id: int, score: int) {
      var found, slot, reusable := this.Find(id);
      if found {
        this.UpdateValueAt(id, score, slot);
        return;
      }
      if !reusable || 2 * (this.documentCount + 1) > this.slots.Length {
        this.GrowStore();
        found, slot, reusable := this.Find(id);
      }
      if found {
        this.UpdateValueAt(id, score, slot);
      } else if reusable {
        this.StoreAt(id, score, slot);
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

    method {:verify false} Seed(id: int, score: int) {
      this.Put(id, score);
      this.ranges.SeedDocument(score, id);
    }

    method {:verify false} SeedExternal(id: int, score: int) {
      this.ranges.SeedDocument(score, id);
    }

    method {:verify false} AddQuery(minScore: int, maxScore: int, limit: nat) returns (id: nat, retrievals: seq<Retrieval>) {
      id := this.ranges.AddQuery(minScore, maxScore, limit);
      var docs := this.ranges.GetDocs(id);
      var output := new Retrieval[|docs|];
      var index := 0;
      while index < |docs| {
        var found, score := this.Lookup(docs[index]);
        assert found;
        output[index] := Retrieval(docs[index], score, id);
        index := index + 1;
      }
      retrievals := output[..];
    }

    method {:verify false} RemoveQuery(id: nat) {
      this.ranges.RemoveQuery(id);
    }

    method {:verify false} AddQueryDeferred(minScore: int, maxScore: int, limit: nat) returns (id: nat) {
      id := this.ranges.AddQuery(minScore, maxScore, limit);
      var docs := this.ranges.GetDocs(id);
      var index := 0;
      while index < |docs| {
        var ignored := this.retrievalWorker.Register(docs[index], id);
        index := index + 1;
      }
    }

    method {:verify false} ChangeDeferred(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result) {
      result := this.ChangeDeferredCore(id, hasOld, oldScore, hasNew, newScore, true);
    }

    method {:verify false} ChangeDeferredExternal(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result) {
      result := this.ChangeDeferredCore(id, hasOld, oldScore, hasNew, newScore, false);
    }

    method {:verify false} ChangeDeferredCore(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, inMemory: bool) returns (result: Result) {
      var change := this.ChangeCore(id, hasOld, oldScore, hasNew, newScore, inMemory);
      var index := 0;
      while index < |change.retrievals| {
        var retrieval := change.retrievals[index];
        var ignored := this.retrievalWorker.Register(retrieval.docId, retrieval.queryId);
        index := index + 1;
      }
      var resolved := this.retrievalWorker.Resolve(id, 0);
      result := Result(change.docId, change.hasOld, change.oldScore, change.hasNew, change.newScore, change.matchedOld, change.matchedNew, change.evictions, []);
    }

    method {:verify false} BeginRetrieval() returns (started: bool, batchNumber: nat, docs: seq<int>) {
      started := this.retrievalWorker.Begin();
      batchNumber := this.retrievalWorker.processingNumber;
      var batch := this.retrievalWorker.processing;
      var ids := new int[batch.count];
      var index := 0;
      while index < batch.count {
        ids[index] := batch.entries[index].docId;
        index := index + 1;
      }
      docs := ids[..];
    }

    method {:verify false} FinishRetrieval(loaded: seq<LoadedDocument>) returns (docs: seq<RetrievedDocument>) {
      var batch := this.retrievalWorker.processing;
      var output := new RetrievedDocument[batch.count];
      var used := 0;
      var index := 0;
      while index < batch.count {
        var entry := batch.entries[index];
        var loadedIndex := 0;
        while loadedIndex < |loaded| && loaded[loadedIndex].docId != entry.docId {
          loadedIndex := loadedIndex + 1;
        }
        if loadedIndex < |loaded| {
          output[used] := RetrievedDocument(entry.docId, loaded[loadedIndex].score, entry.queries[..entry.count]);
          used := used + 1;
        }
        index := index + 1;
      }
      docs := output[..used];
      this.retrievalWorker.Finish();
    }

    method Change(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int) returns (result: Result)
      requires this.slots.Length > 0 && this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length
      modifies this`documentCount, this.keys, this.values, this.slots, this.ranges
      ensures result.docId == id
      ensures result.hasOld == hasOld && result.oldScore == oldScore
      ensures result.hasNew == hasNew && result.newScore == newScore
    {
      result := this.ChangeCore(id, hasOld, oldScore, hasNew, newScore, true);
    }

    method {:isolate_assertions} ChangeCore(id: int, hasOld: bool, oldScore: int, hasNew: bool, newScore: int, inMemory: bool) returns (result: Result)
      requires !inMemory || (this.slots.Length > 0 && this.keys.Length == this.slots.Length && this.values.Length == this.slots.Length)
      modifies this`documentCount, this.keys, this.values, this.slots, this.ranges
      ensures result.docId == id
      ensures result.hasOld == hasOld && result.oldScore == oldScore
      ensures result.hasNew == hasNew && result.newScore == newScore
      ensures !hasOld ==> result.matchedOld == []
      ensures !hasNew ==> result.matchedNew == []
      ensures this.retrievalWorker == old(this.retrievalWorker)
    {
      if inMemory {
        if hasNew { this.Put(id, newScore); } else { var removed, removedSlot := this.Delete(id); }
      }
      if hasOld && hasNew && oldScore == newScore {
        var covering := this.ranges.Covering(oldScore, id);
        result := Result(id, hasOld, oldScore, hasNew, newScore, covering, covering, [], []);
        return;
      }
      var oldMatches: seq<int> := [];
      var newMatches: seq<int> := [];
      var blocked: seq<int> := [];
      if hasOld { oldMatches := this.ranges.RemoveDocument(oldScore, id); }
      if hasNew { newMatches, blocked := this.ranges.AddDocument(newScore, id); }

      var retrievals := new Retrieval[|oldMatches|];
      var retrievalCount := 0;
      var index := 0;
      while index < |oldMatches|
        invariant index <= |oldMatches|
        invariant retrievalCount <= index
      {
        var queryId := oldMatches[index];
        if queryId >= 0 && !(queryId in newMatches) {
          var hasReplacement, replacement := this.ranges.FillGap(queryId as nat);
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

      var evictions := new Eviction[|blocked|];
      var evictionCount := 0;
      index := 0;
      while index < |blocked|
        invariant index <= |blocked|
        invariant evictionCount <= index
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
      result := Result(id, hasOld, oldScore, hasNew, newScore, oldMatches, newMatches, evictions[..evictionCount], retrievals[..retrievalCount]);
    }
  }
}