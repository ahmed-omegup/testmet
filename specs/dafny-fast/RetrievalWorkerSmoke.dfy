include "RetrievalWorker.dfy"

module FastRetrievalWorkerSmoke {
  import opened FastRetrievalWorker

  method FourFailedLoads(worker: RetrievalWorker)
    requires worker.processing.count > 0 && worker.failures == 0 && !worker.exhausted
    modifies worker
    ensures worker.exhausted && worker.failures == 3
    ensures worker.pending == old(worker.pending) && worker.processing == old(worker.processing)
  {
    worker.LoadFailed();
    worker.LoadFailed();
    worker.LoadFailed();
    worker.LoadFailed();
  }

  method ResolveStaleHintPrefersProcessing(worker: RetrievalWorker, docId: int, processingQueryId: int, pendingQueryId: int) returns (removed: bool)
    requires worker.Valid()
    requires worker.processing.Contains(docId, processingQueryId)
    requires worker.pending.Contains(docId, pendingQueryId)
    modifies worker, worker.pending, worker.processing, worker.pending.entries, worker.processing.entries
    modifies worker.pending.entries[..worker.pending.count], worker.processing.entries[..worker.processing.count]
    modifies set position: int | 0 <= position < worker.pending.count && worker.pending.entries[position] != null :: worker.pending.entries[position].queries
    modifies set position: int | 0 <= position < worker.processing.count && worker.processing.entries[position] != null :: worker.processing.entries[position].queries
    ensures worker.Valid()
    ensures worker.pending.Snapshot() == old(worker.pending.Snapshot())
    ensures docId !in worker.processing.Snapshot()
    ensures docId in worker.pending.Snapshot()
  {
    var pendingBefore := worker.pending.Snapshot();
    removed := worker.Resolve(docId, 0);
    assert removed;
    assert worker.pending.Snapshot() == pendingBefore;
    assert worker.pending.Snapshot() == old(worker.pending.Snapshot());
    assert docId !in worker.processing.Snapshot();
    assert docId in worker.pending.Snapshot();
  }

  method ResolvePendingHintPrefersPending(worker: RetrievalWorker, docId: int, processingQueryId: int, pendingQueryId: int) returns (removed: bool)
    requires worker.Valid()
    requires worker.processing.Contains(docId, processingQueryId)
    requires worker.pending.Contains(docId, pendingQueryId)
    modifies worker, worker.pending, worker.processing, worker.pending.entries, worker.processing.entries
    modifies worker.pending.entries[..worker.pending.count], worker.processing.entries[..worker.processing.count]
    modifies set position: int | 0 <= position < worker.pending.count && worker.pending.entries[position] != null :: worker.pending.entries[position].queries
    modifies set position: int | 0 <= position < worker.processing.count && worker.processing.entries[position] != null :: worker.processing.entries[position].queries
    ensures worker.Valid()
    ensures worker.processing.Snapshot() == old(worker.processing.Snapshot())
    ensures docId !in worker.pending.Snapshot()
    ensures docId in worker.processing.Snapshot()
  {
    var processingBefore := worker.processing.Snapshot();
    var pendingBatch := worker.pendingNumber;
    removed := worker.Resolve(docId, pendingBatch);
    assert removed;
    assert worker.processing.Snapshot() == processingBefore;
    assert worker.processing.Snapshot() == old(worker.processing.Snapshot());
    assert docId !in worker.pending.Snapshot();
    assert docId in worker.processing.Snapshot();
  }

  method {:verify false} Main() {
    var entry := new BatchEntry(7, 1);
    entry.Add(1);
    expect entry.queries[..entry.count] == [1];
    entry.Add(2);
    entry.Add(3);
    entry.Add(4);
    entry.Add(5);
    expect entry.queries[..entry.count] == [1, 2, 3, 4, 5];
    var entryRemoved := entry.Remove(3);
    expect entryRemoved && entry.queries[..entry.count] == [1, 2, 4, 5];
    entryRemoved := entry.Remove(8);
    expect !entryRemoved && entry.queries[..entry.count] == [1, 2, 4, 5];
    entryRemoved := entry.Remove(1);
    expect entryRemoved && entry.queries[..entry.count] == [2, 4, 5];
    entryRemoved := entry.Remove(5);
    expect entryRemoved && entry.queries[..entry.count] == [2, 4];
    var batch := new Batch();
    var index := 0;
    while index < 12 {
      batch.Register(index, index + 100);
      index := index + 1;
    }
    var found, position := batch.Find(5);
    expect found && position == 5 && batch.count == 12;
    var batchRemoved := batch.Resolve(5);
    expect batchRemoved && batch.count == 11 && batch.entries[5].docId == 6;
    expect batch.entries[batch.count] == null;
    found, position := batch.Find(5);
    expect !found && position == batch.count;
    batchRemoved := batch.Resolve(42);
    expect !batchRemoved && batch.count == 11;
    var worker := new RetrievalWorker();
    var first := worker.Register(5, 1);
    var same := worker.Register(5, 2);
    expect first == same && worker.pending.count == 1;
    var started := worker.Begin();
    expect started && worker.processing.count == 1;
    var next := worker.Register(5, 3);
    var removed := worker.Cancel(5, 3, first);
    expect !removed;
    removed := ResolveStaleHintPrefersProcessing(worker, 5, 1, 3);
    expect removed && worker.processing.count == 0 && worker.pending.count == 1;
    removed := worker.Cancel(5, 3, next);
    expect removed && worker.pending.count == 0;
    var pendingOnly := new RetrievalWorker();
    var pendingOnlyBatch := pendingOnly.Register(6, 10);
    removed := pendingOnly.Resolve(6, 0);
    expect removed && pendingOnly.pending.count == 0;
    var pendingOnlyFound, pendingOnlyPosition := pendingOnly.processing.Find(6);
    expect !pendingOnlyFound;
    pendingOnlyBatch := pendingOnly.Register(6, 11);
    removed := pendingOnly.Resolve(6, pendingOnlyBatch);
    expect removed && pendingOnly.pending.count == 0;
    var pendingHintWorker := new RetrievalWorker();
    var processingBatch := pendingHintWorker.Register(9, 20);
    started := pendingHintWorker.Begin();
    expect started;
    var pendingBatch := pendingHintWorker.Register(9, 21);
    var pendingResolved := ResolvePendingHintPrefersPending(pendingHintWorker, 9, 20, 21);
    var processingHasDoc, processingPosition := pendingHintWorker.processing.Find(9);
    var pendingHasDoc, pendingPosition := pendingHintWorker.pending.Find(9);
    expect pendingResolved && processingHasDoc && !pendingHasDoc;
    var registeredBatch := worker.Register(8, 4);
    assert registeredBatch == worker.pendingNumber;
    assert worker.pending.Contains(8, 4);
    assert worker.Valid();
    started := worker.Begin();
    FourFailedLoads(worker);
    expect worker.exhausted && worker.processing.count == 1;
    var restarted := worker.RetryFailed();
    expect restarted && !worker.exhausted;
    worker.Finish();
    worker.Stop();
    print "retrieval worker smoke passed\n";
  }
}