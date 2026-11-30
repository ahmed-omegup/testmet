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
    removed := worker.Resolve(5, first);
    expect removed && worker.processing.count == 0 && worker.pending.count == 1;
    removed := worker.Cancel(5, 3, next);
    expect removed && worker.pending.count == 0;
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