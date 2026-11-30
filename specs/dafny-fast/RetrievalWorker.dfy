module FastRetrievalWorker {
  ghost predicate UniqueQueryIds(ids: seq<int>) {
    forall left, right :: 0 <= left < right < |ids| ==> ids[left] != ids[right]
  }

  class BatchEntry {
    var docId: int
    var queries: array<int>
    var count: nat

    constructor(docId: int, queryId: int)
      ensures 0 < this.queries.Length && this.count <= this.queries.Length
      ensures this.docId == docId && this.queries[..this.count] == [queryId]
      ensures UniqueQueryIds(this.queries[..this.count])
      ensures fresh(this.queries)
    {
      this.docId := docId;
      var initial := new int[4];
      initial[0] := queryId;
      this.queries := initial;
      this.count := 1;
    }

    method Add(queryId: int)
      requires 0 < this.queries.Length && this.count <= this.queries.Length
      modifies this, this.queries
      ensures 0 < this.queries.Length && this.count <= this.queries.Length
      ensures this.docId == old(this.docId)
      ensures this.queries == old(this.queries) || fresh(this.queries)
      ensures this.queries[..this.count] ==
        (if queryId in old(this.queries[..this.count]) then old(this.queries[..this.count])
         else old(this.queries[..this.count]) + [queryId])
      ensures UniqueQueryIds(old(this.queries[..this.count])) ==> UniqueQueryIds(this.queries[..this.count])
    {
      ghost var before := this.queries[..this.count];
      var index := 0;
      while index < this.count
        invariant 0 <= index <= this.count <= this.queries.Length
        invariant this.docId == old(this.docId)
        invariant 0 < this.queries.Length
        invariant this.queries[..this.count] == before
        invariant queryId !in this.queries[..index]
      {
        if this.queries[index] == queryId { return; }
        index := index + 1;
      }
      if this.count == this.queries.Length {
        var expanded := new int[2 * this.queries.Length];
        index := 0;
        while index < this.count
          invariant 0 <= index <= this.count <= this.queries.Length
          invariant this.docId == old(this.docId)
          invariant 0 < this.queries.Length && expanded.Length == 2 * this.queries.Length
          invariant this.queries[..this.count] == before
          invariant expanded[..index] == before[..index]
        {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      this.queries[this.count] := queryId;
      this.count := this.count + 1;
    }

    method {:isolate_assertions} Remove(queryId: int) returns (removed: bool)
      requires this.count <= this.queries.Length
      modifies this, this.queries
      ensures this.queries == old(this.queries) && this.count <= this.queries.Length
      ensures this.docId == old(this.docId)
      ensures removed <==> queryId in old(this.queries[..this.count])
      ensures !removed ==> this.queries[..this.count] == old(this.queries[..this.count])
      ensures removed ==> exists index ::
        0 <= index < |old(this.queries[..this.count])| &&
        old(this.queries[..this.count])[index] == queryId &&
        queryId !in old(this.queries[..this.count])[..index] &&
        this.queries[..this.count] == old(this.queries[..this.count])[..index] + old(this.queries[..this.count])[index + 1..]
      ensures UniqueQueryIds(old(this.queries[..this.count])) ==> UniqueQueryIds(this.queries[..this.count])
    {
      ghost var before := this.queries[..this.count];
      var index := 0;
      while index < this.count && this.queries[index] != queryId
        invariant 0 <= index <= this.count <= this.queries.Length
        invariant this.queries[..this.count] == before
        invariant queryId !in before[..index]
      { index := index + 1; }
      removed := index < this.count;
      if !removed { return; }
      ghost var foundIndex := index;
      while index + 1 < this.count
        invariant 0 <= foundIndex <= index < this.count <= this.queries.Length
        invariant this.queries == old(this.queries)
        invariant |before| == this.count && before[foundIndex] == queryId
        invariant queryId !in before[..foundIndex]
        invariant this.queries[..foundIndex] == before[..foundIndex]
        invariant this.queries[foundIndex..index] == before[foundIndex + 1..index + 1]
        invariant this.queries[index..this.count] == before[index..]
        modifies this.queries
      {
        ghost var prefix := this.queries[foundIndex..index];
        ghost var suffix := this.queries[index + 1..this.count];
        assert suffix == before[index + 1..];
        assert this.queries[index + 1] == before[index + 1];
        this.queries[index] := this.queries[index + 1];
        assert this.queries[foundIndex..index + 1] == prefix + [before[index + 1]];
        assert this.queries[index + 1..this.count] == suffix;
        assert before[foundIndex + 1..index + 2] == before[foundIndex + 1..index + 1] + [before[index + 1]];
        index := index + 1;
      }
      assert index + 1 == this.count;
      assert this.queries[..index] == this.queries[..foundIndex] + this.queries[foundIndex..index];
      assert before[foundIndex + 1..] == before[foundIndex + 1..index + 1];
      this.count := this.count - 1;
      assert before == old(this.queries[..this.count]);
      assert before[foundIndex] == queryId && queryId !in before[..foundIndex];
      assert this.queries[..this.count] == before[..foundIndex] + before[foundIndex + 1..];
    }
  }

  class Batch {
    var entries: array<BatchEntry?>
    var count: nat

    constructor()
      ensures this.count == 0 && this.entries.Length > 0
      ensures fresh(this.entries)
    {
      this.entries := new BatchEntry?[8];
      this.count := 0;
    }

    method Find(docId: int) returns (found: bool, index: nat)
      requires this.count <= this.entries.Length
      requires forall position :: 0 <= position < this.count ==> this.entries[position] != null
      ensures index <= this.count
      ensures found <==> index < this.count
      ensures found ==> this.entries[index] != null && this.entries[index].docId == docId
      ensures forall position :: 0 <= position < index ==> this.entries[position] != null && this.entries[position].docId != docId
    {
      index := 0;
      while index < this.count && this.entries[index].docId != docId
        invariant 0 <= index <= this.count <= this.entries.Length
        invariant forall position :: 0 <= position < this.count ==> this.entries[position] != null
        invariant forall position :: 0 <= position < index ==> this.entries[position] != null && this.entries[position].docId != docId
      { index := index + 1; }
      found := index < this.count;
    }

    method {:verify false} Register(docId: int, queryId: int) {
      var found, index := this.Find(docId);
      if found { this.entries[index].Add(queryId); return; }
      if this.count == this.entries.Length {
        var expanded := new BatchEntry?[2 * this.entries.Length];
        index := 0;
        while index < this.count {
          expanded[index] := this.entries[index];
          index := index + 1;
        }
        this.entries := expanded;
      }
      this.entries[this.count] := new BatchEntry(docId, queryId);
      this.count := this.count + 1;
    }

    method RemoveAt(index: nat)
      requires this.count <= this.entries.Length && index < this.count
      modifies this, this.entries
      ensures this.entries == old(this.entries)
      ensures this.count + 1 == old(this.count)
      ensures this.entries[..this.count] == old(this.entries[..this.count])[..index] + old(this.entries[..this.count])[index + 1..]
      ensures this.entries[this.count] == null
    {
      ghost var before := this.entries[..this.count];
      var next := index;
      while next + 1 < this.count
        invariant 0 <= index <= next < this.count <= this.entries.Length
        invariant this.entries == old(this.entries) && |before| == this.count
        invariant this.entries[..index] == before[..index]
        invariant this.entries[index..next] == before[index + 1..next + 1]
        invariant this.entries[next..this.count] == before[next..]
        modifies this.entries
      {
        ghost var prefix := this.entries[index..next];
        ghost var suffix := this.entries[next + 1..this.count];
        assert suffix == before[next + 1..];
        assert this.entries[next + 1] == before[next + 1];
        this.entries[next] := this.entries[next + 1];
        assert this.entries[index..next + 1] == prefix + [before[next + 1]];
        assert this.entries[next + 1..this.count] == suffix;
        assert before[index + 1..next + 2] == before[index + 1..next + 1] + [before[next + 1]];
        next := next + 1;
      }
      this.count := this.count - 1;
      this.entries[this.count] := null;
    }

    method Resolve(docId: int) returns (removed: bool)
      requires this.count <= this.entries.Length
      requires forall position :: 0 <= position < this.count ==> this.entries[position] != null
      modifies this, this.entries
      ensures this.entries == old(this.entries) && this.count <= this.entries.Length
      ensures forall position :: 0 <= position < this.count ==> this.entries[position] != null
      ensures removed <==> exists position :: 0 <= position < old(this.count) && old(this.entries[position]) != null && old(this.entries[position].docId) == docId
      ensures !removed ==> this.entries[..this.count] == old(this.entries[..this.count])
      ensures removed ==> (exists position :: 0 <= position < old(this.count) &&
        old(this.entries[position]) != null && old(this.entries[position].docId) == docId &&
        this.entries[..this.count] == old(this.entries[..this.count])[..position] + old(this.entries[..this.count])[position + 1..])
    {
      var found, index := this.Find(docId);
      removed := found;
      if found { this.RemoveAt(index); }
    }

    method {:verify false} Cancel(docId: int, queryId: int) returns (removed: bool) {
      var found, index := this.Find(docId);
      removed := false;
      if !found { return; }
      var entry := this.entries[index];
      removed := entry.Remove(queryId);
      if removed && entry.count == 0 { this.RemoveAt(index); }
    }
  }

  class RetrievalWorker {
    var pending: Batch
    var processing: Batch
    var pendingNumber: nat
    var processingNumber: nat
    var stopped: bool
    var failures: nat
    var exhausted: bool

    constructor() {
      this.pending := new Batch();
      this.processing := new Batch();
      this.pendingNumber, this.processingNumber := 1, 0;
      this.stopped, this.exhausted := false, false;
      this.failures := 0;
    }

    method {:verify false} Register(docId: int, queryId: int) returns (batchNumber: nat) {
      expect !this.stopped && !this.exhausted;
      this.pending.Register(docId, queryId);
      batchNumber := this.pendingNumber;
    }

    method {:verify false} Cancel(docId: int, queryId: int, batchNumber: nat) returns (removed: bool) {
      removed := false;
      if batchNumber == this.pendingNumber { removed := this.pending.Cancel(docId, queryId); }
    }

    method {:verify false} Resolve(docId: int, batchHint: nat) returns (removed: bool) {
      removed := false;
      if batchHint != 0 && batchHint == this.processingNumber {
        removed := this.processing.Resolve(docId);
      } else if batchHint != 0 && batchHint == this.pendingNumber {
        removed := this.pending.Resolve(docId);
      }
      if !removed && this.processingNumber != 0 { removed := this.processing.Resolve(docId); }
      if !removed { removed := this.pending.Resolve(docId); }
      if this.processing.count == 0 { this.processingNumber := 0; }
    }

    method {:verify false} Begin() returns (started: bool) {
      started := false;
      if this.processing.count != 0 || this.pending.count == 0 || this.exhausted { return; }
      this.processing := this.pending;
      this.processingNumber := this.pendingNumber;
      this.pending := new Batch();
      this.pendingNumber := this.pendingNumber + 1;
      this.failures := 0;
      started := true;
    }

    method LoadFailed()
      modifies this
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped)
      ensures this.failures == (if old(this.processing.count) == 0 then 0 else if old(this.failures) >= 3 then old(this.failures) else old(this.failures) + 1)
      ensures this.exhausted == (old(this.exhausted) || (old(this.processing.count) > 0 && old(this.failures) >= 3))
    {
      if this.processing.count == 0 { this.failures := 0; }
      else if this.failures >= 3 { this.exhausted := true; }
      else { this.failures := this.failures + 1; }
    }

    method RetryFailed() returns (restarted: bool)
      modifies this
      ensures restarted == old(this.exhausted)
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.stopped == old(this.stopped)
      ensures this.exhausted == false
      ensures this.failures == (if restarted then 0 else old(this.failures))
    {
      restarted := this.exhausted;
      if restarted { this.exhausted, this.failures := false, 0; }
    }

    method {:verify false} Finish() {
      this.processing := new Batch();
      this.processingNumber, this.failures := 0, 0;
    }

    method Stop()
      modifies this
      ensures this.stopped
      ensures this.pending == old(this.pending) && this.processing == old(this.processing)
      ensures this.pendingNumber == old(this.pendingNumber) && this.processingNumber == old(this.processingNumber)
      ensures this.failures == old(this.failures) && this.exhausted == old(this.exhausted)
    { this.stopped := true; }
  }
}