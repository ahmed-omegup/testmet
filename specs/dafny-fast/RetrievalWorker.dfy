module FastRetrievalWorker {
  class BatchEntry {
    var docId: int
    var queries: array<int>
    var count: nat

    constructor(docId: int, queryId: int) {
      this.docId := docId;
      var initial := new int[4];
      initial[0] := queryId;
      this.queries := initial;
      this.count := 1;
    }

    method {:verify false} Add(queryId: int) {
      var index := 0;
      while index < this.count {
        if this.queries[index] == queryId { return; }
        index := index + 1;
      }
      if this.count == this.queries.Length {
        var expanded := new int[2 * this.queries.Length];
        index := 0;
        while index < this.count {
          expanded[index] := this.queries[index];
          index := index + 1;
        }
        this.queries := expanded;
      }
      this.queries[this.count] := queryId;
      this.count := this.count + 1;
    }

    method {:verify false} Remove(queryId: int) returns (removed: bool) {
      var index := 0;
      while index < this.count && this.queries[index] != queryId { index := index + 1; }
      removed := index < this.count;
      if !removed { return; }
      while index + 1 < this.count {
        this.queries[index] := this.queries[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
    }
  }

  class Batch {
    var entries: array<BatchEntry?>
    var count: nat

    constructor() {
      this.entries := new BatchEntry?[8];
      this.count := 0;
    }

    method {:verify false} Find(docId: int) returns (found: bool, index: nat) {
      index := 0;
      while index < this.count && this.entries[index].docId != docId { index := index + 1; }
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

    method {:verify false} RemoveAt(index: nat) {
      var next := index;
      while next + 1 < this.count {
        this.entries[next] := this.entries[next + 1];
        next := next + 1;
      }
      this.count := this.count - 1;
      this.entries[this.count] := null;
    }

    method {:verify false} Resolve(docId: int) returns (removed: bool) {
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

    method {:verify false} LoadFailed() {
      if this.processing.count == 0 { this.failures := 0; }
      else if this.failures >= 3 { this.exhausted := true; }
      else { this.failures := this.failures + 1; }
    }

    method {:verify false} RetryFailed() returns (restarted: bool) {
      restarted := this.exhausted;
      if restarted { this.exhausted, this.failures := false, 0; }
    }

    method {:verify false} Finish() {
      this.processing := new Batch();
      this.processingNumber, this.failures := 0, 0;
    }

    method {:verify false} Stop() { this.stopped := true; }
  }
}