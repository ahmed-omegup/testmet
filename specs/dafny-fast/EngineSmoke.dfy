include "Engine.dfy"

module FastEngineSmoke {
  import opened FastEngine
  import opened FastIndexes
  import opened FastIndexSpec

  method {:isolate_assertions} InitialChanges()
  {
    var engine := new Engine(0, 0);
    var first := engine.Change(1, false, 0, true, 10);
    assert engine.TableValid() && engine.ranges.IndexesReady();
    assert PairsOf(engine.ranges.docs.Entries()) == {(10, 1)};
    var second := engine.Change(2, false, 0, true, 20);
    assert PairsOf(engine.ranges.docs.Entries()) == {(10, 1), (20, 2)};
  }

  method {:isolate_assertions} InitialQuery()
  {
    var engine := new Engine(0, 0);
    var id, retrievals := engine.AddQuery(0, 100, 2);
    assert id == 1 && retrievals == [];
    assert engine.TableValid() && engine.ranges.IndexesReady();
  }

  method {:isolate_assertions} SequentialInsertLifecycle()
  {
    var engine := new Engine(2, 8);
    assert engine.TableIndexConsistent();
    assert !engine.Contains(1);
    var first := engine.Change(1, false, 0, true, 10);
    assert engine.HasValue(1, 10);
    assert !engine.Contains(2);
    var second := engine.Change(2, false, 0, true, 20);
    assert engine.HasValue(2, 20);
    assert engine.TableValid() && engine.ranges.IndexesReady();
    assert engine.TableIndexConsistent();
    assert PairsOf(engine.ranges.docs.Entries()) == {(10, 1), (20, 2)};
    assert engine.Contains(1) && engine.Contains(2);
    var queryId, initial := engine.AddQuery(0, 100, 1);
    assert queryId == 1 && engine.TableIndexConsistent();
    assert queryId in EntryIdsOf(engine.ranges.queryIndex.Entries());
  }

  method {:isolate_assertions} OldMatchEvent(engine: Engine, id: int, unchangedScore: bool)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires engine.ranges.docs.Entries() == [(10, id)]
    requires engine.ranges.queryIndex.Entries() == {IndexEntry(7, 0, 100, 2)}
    requires !unchangedScore ==> engine.ranges.UpdateReady(10, id, true)
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots,
      engine.ranges.docs.Repr, engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
  {
    label BeforeChange:
    var result := engine.Change(id, true, 10, unchangedScore, 10);
    assert old@BeforeChange(engine.ranges.docs.Entries()) == [(10, id)];
    assert old@BeforeChange(engine.ranges.queryIndex.Entries()) == {IndexEntry(7, 0, 100, 2)};
    assert EntriesBeforeRank(old@BeforeChange(engine.ranges.docs.Entries()), 10, true, id) == 0;
    assert EntryMatches(IndexEntry(7, 0, 100, 2), 10,
      EntriesBeforeRank(old@BeforeChange(engine.ranges.docs.Entries()), 10, true, id));
    assert exists entry: IndexEntry :: (entry in old@BeforeChange(engine.ranges.queryIndex.Entries()) &&
      entry.id == 7 &&
      EntryMatches(entry, 10, EntriesBeforeRank(old@BeforeChange(engine.ranges.docs.Entries()), 10, true, id)));
    assert 7 in result.matchedOld;
    assert forall queryId: int :: queryId in result.matchedOld ==> queryId == 7;
    if unchangedScore {
      assert result.matchedNew == result.matchedOld;
      assert result.retrievals == [] && result.evictions == [];
    } else {
      assert result.matchedNew == [];
    }
  }

  method {:isolate_assertions} InsertMatchEvent(engine: Engine, existingId: int, newId: int)
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires engine.ranges.docs.Entries() == [(10, existingId)]
    requires newId != existingId
    requires forall pair: (int, int) :: pair in PairsOf(engine.ranges.docs.Entries()) ==> pair.1 != newId
    requires engine.ranges.queryIndex.Entries() ==
      {IndexEntry(7, 0, 100, 2), IndexEntry(8, 0, 100, 1)}
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots,
      engine.ranges.docs.Repr, engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
  {
    label BeforeChange:
    var result := engine.Change(newId, false, 0, true, 20);
    assert old@BeforeChange(engine.ranges.docs.Entries()) == [(10, existingId)];
    assert old@BeforeChange(engine.ranges.queryIndex.Entries()) ==
      {IndexEntry(7, 0, 100, 2), IndexEntry(8, 0, 100, 1)};
    assert EntriesBeforeRank(old@BeforeChange(engine.ranges.docs.Entries()), 20, true, newId) == 1;
    assert EntryMatches(IndexEntry(7, 0, 100, 2), 20, 1);
    assert exists entry: IndexEntry :: (entry in old@BeforeChange(engine.ranges.queryIndex.Entries()) &&
      entry.id == 7 &&
      EntryMatches(entry, 20, EntriesBeforeRank(old@BeforeChange(engine.ranges.docs.Entries()), 20, true, newId)));
    assert 7 in result.matchedNew && 8 !in result.matchedNew;
    assert forall queryId: int :: queryId in result.matchedNew ==> queryId == 7;
  }

  method {:isolate_assertions} EmptyRetrieval()
  {
    var engine := new Engine(0, 0);
    var started, batchNumber, ids := engine.BeginRetrieval();
    assert !started && batchNumber == 0 && ids == [];
    var docs := engine.FinishRetrieval([]);
    assert docs == [] && engine.retrievalWorker.Valid();
  }

  method {:isolate_assertions} SingleRetrieval(engine: Engine, score: int)
    requires engine.retrievalWorker.Valid() && !engine.retrievalWorker.exhausted
    requires engine.retrievalWorker.processing.count == 0 && engine.retrievalWorker.pending.count == 1
    modifies engine.retrievalWorker
  {
    var pending := engine.retrievalWorker.pending;
    var entry := pending.entries[0];
    var id := entry.docId;
    var queries := entry.queries[..entry.count];
    var started, batchNumber, ids := engine.BeginRetrieval();
    assert started && ids == [id];
    assert engine.retrievalWorker.processing == pending && pending.count == 1;
    label BeforeFinish:
    var docs := engine.FinishRetrieval([LoadedDocument(id, score)]);
    assert 0 < old@BeforeFinish(engine.retrievalWorker.processing.count);
    assert old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId) == id;
    assert [LoadedDocument(id, score)][0].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId);
    assert exists j: nat :: (j < 1 &&
      [LoadedDocument(id, score)][j].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId));
    assert exists doc: RetrievedDocument :: doc in docs && doc.docId == id;
    assert |docs| == 1;
    assert docs[0] in docs;
    assert exists i: nat, j: nat :: (i < old@BeforeFinish(engine.retrievalWorker.processing.count) &&
      j < 1 && docs[0].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].docId) &&
      docs[0].queries == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].queries[..engine.retrievalWorker.processing.entries[i].count]) &&
      docs[0].docId == [LoadedDocument(id, score)][j].docId &&
      docs[0].score == [LoadedDocument(id, score)][j].score);
    assert docs == [RetrievedDocument(id, score, queries)];
  }

  method {:isolate_assertions} DuplicateLoadedDocument(engine: Engine, score: int, laterScore: int)
    requires engine.retrievalWorker.Valid()
    requires engine.retrievalWorker.processing.count == 1
    modifies engine.retrievalWorker
  {
    var entry := engine.retrievalWorker.processing.entries[0];
    var id := entry.docId;
    var queries := entry.queries[..entry.count];
    var loaded := [LoadedDocument(id + 1, 0), LoadedDocument(id, score), LoadedDocument(id, laterScore)];
    label BeforeFinish:
    var docs := engine.FinishRetrieval(loaded);
    assert 0 < old@BeforeFinish(engine.retrievalWorker.processing.count);
    assert old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId) == id;
    assert loaded[1].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId);
    assert exists j: nat :: (j < |loaded| &&
      loaded[j].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId));
    assert exists doc: RetrievedDocument :: doc in docs && doc.docId == id;
    assert |docs| == 1;
    assert docs[0].docId == id;
    assert exists i: nat, j: nat :: (i < old@BeforeFinish(engine.retrievalWorker.processing.count) &&
      j < |loaded| && docs[0].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].docId) &&
      docs[0].queries == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].queries[..engine.retrievalWorker.processing.entries[i].count]) &&
      docs[0].docId == loaded[j].docId && docs[0].score == loaded[j].score &&
      (forall earlier: nat :: earlier < j ==> loaded[earlier].docId != docs[0].docId));
    ghost var i: nat, j: nat :| i < old@BeforeFinish(engine.retrievalWorker.processing.count) &&
      j < |loaded| && docs[0].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].docId) &&
      docs[0].queries == old@BeforeFinish(engine.retrievalWorker.processing.entries[i].queries[..engine.retrievalWorker.processing.entries[i].count]) &&
      docs[0].docId == loaded[j].docId && docs[0].score == loaded[j].score &&
      (forall earlier: nat :: earlier < j ==> loaded[earlier].docId != docs[0].docId);
    assert i == 0 && j == 1;
    assert docs == [RetrievedDocument(id, score, queries)];
  }

  method {:isolate_assertions} RetrievalOrder(engine: Engine)
    requires engine.retrievalWorker.Valid()
    requires engine.retrievalWorker.processing.count == 3
    modifies engine.retrievalWorker
  {
    var batch := engine.retrievalWorker.processing;
    var first := batch.entries[0].docId;
    var middle := batch.entries[1].docId;
    var last := batch.entries[2].docId;
    assert first != middle && first != last && middle != last;
    var loaded := [LoadedDocument(last, 30), LoadedDocument(first, 10)];
    label BeforeFinish:
    var docs := engine.FinishRetrieval(loaded);
    assert old@BeforeFinish(engine.retrievalWorker.processing.count) == 3;
    assert old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId) == first;
    assert old@BeforeFinish(engine.retrievalWorker.processing.entries[1].docId) == middle;
    assert old@BeforeFinish(engine.retrievalWorker.processing.entries[2].docId) == last;
    assert loaded[1].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId);
    assert loaded[0].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[2].docId);
    assert exists j: nat :: (j < |loaded| && loaded[j].docId ==
      old@BeforeFinish(engine.retrievalWorker.processing.entries[0].docId));
    assert exists j: nat :: (j < |loaded| && loaded[j].docId ==
      old@BeforeFinish(engine.retrievalWorker.processing.entries[2].docId));
    assert exists doc: RetrievedDocument :: doc in docs && doc.docId == first;
    assert exists doc: RetrievedDocument :: doc in docs && doc.docId == last;
    assert forall doc: RetrievedDocument :: doc in docs ==> doc.docId == first || doc.docId == last;
    ghost var firstIndex: nat :| firstIndex < |docs| && docs[firstIndex].docId == first;
    ghost var lastIndex: nat :| lastIndex < |docs| && docs[lastIndex].docId == last;
    assert firstIndex != lastIndex;
    assert |docs| >= 2;
    if |docs| == 3 {
      assert docs[0].docId != docs[1].docId && docs[0].docId != docs[2].docId &&
        docs[1].docId != docs[2].docId;
      assert docs[0].docId == first || docs[0].docId == last;
      assert docs[1].docId == first || docs[1].docId == last;
      assert docs[2].docId == first || docs[2].docId == last;
      assert false;
    }
    assert |docs| == 2;
    ghost var positions: seq<nat> :| |positions| == |docs| &&
      (forall k: nat :: k < |docs| ==> (positions[k] < old@BeforeFinish(engine.retrievalWorker.processing.count) &&
        docs[k].docId == old@BeforeFinish(engine.retrievalWorker.processing.entries[positions[k]].docId))) &&
      (forall k: nat, l: nat :: k < l < |docs| ==> positions[k] < positions[l]);
    assert positions[0] < positions[1] < 3;
    assert docs[0].docId == first && docs[1].docId == last;
    assert docs[0].score == 10 && docs[1].score == 30;
  }

  method {:isolate_assertions} TwoChanges(engine: Engine, firstId: int, secondId: int, score: int)
    requires firstId != secondId
    requires engine.TableValid() && engine.ranges.IndexesReady()
    requires engine.TableIndexConsistent()
    requires forall pair: (int, int) :: pair in PairsOf(engine.ranges.docs.Entries()) ==>
      pair.1 != firstId && pair.1 != secondId
    requires (score, firstId) !in PairsOf(engine.ranges.docs.Entries())
    requires (score, secondId) !in PairsOf(engine.ranges.docs.Entries())
    requires {engine, engine.keys, engine.values, engine.slots} *
      ({engine.ranges, engine.ranges.queries} + engine.ranges.docs.Repr +
        engine.ranges.queryIndex.Repr + engine.ranges.QueryObjects()) == {}
    modifies engine`keys, engine`values, engine`slots, engine`documentCount,
      engine.keys, engine.values, engine.slots,
      engine.ranges.docs.Repr, engine.ranges.queryIndex.Repr, engine.ranges.QueryObjects()
    ensures engine.TableValid() && engine.ranges.IndexesReady()
    ensures PairsOf(engine.ranges.docs.Entries()) ==
      PairsOf(old(engine.ranges.docs.Entries())) + {(score, firstId), (score, secondId)}
  {
    var first := engine.Change(firstId, false, 0, true, score);
    var second := engine.Change(secondId, false, 0, true, score);
  }

  method TableLifecycle()
  {
    var engine := new Engine(2, 0);
    assert engine.TableValid() && engine.ActiveSlots() == {};
    var found, slot, reusable := engine.Find(-1);
    assert !found && reusable;
    engine.StoreAt(-1, 10, slot);
    assert engine.TableValid() && engine.HasValue(-1, 10);
    found, slot, reusable := engine.Find(-1);
    assert found;
    engine.UpdateValueAt(-1, 20, slot);
    assert engine.TableValid() && engine.HasValue(-1, 20);
    var removed, removedSlot := engine.Delete(-1);
    assert removed && engine.TableValid() && !engine.Contains(-1);
    found, slot, reusable := engine.Find(-1);
    assert !found && reusable;
    engine.StoreAt(-1, 30, slot);
    assert engine.TableValid() && engine.HasValue(-1, 30);
  }

  method GrowPutLifecycle()
  {
    var engine := new Engine(1, 0);
    engine.Put(-1, 10);
    engine.Put(-8, 20);
    assert engine.TableValid() && engine.documentCount == 2;
    assert engine.HasValue(-1, 10) && engine.HasValue(-8, 20);
    var oldLength := engine.slots.Length;
    engine.GrowStore();
    assert engine.TableValid() && engine.slots.Length == 2 * oldLength + 1;
    assert engine.documentCount == 2 && engine.HasValue(-1, 10) && engine.HasValue(-8, 20);
    engine.Put(-1, 30);
    assert engine.TableValid() && engine.documentCount == 2;
    assert engine.HasValue(-1, 30) && engine.HasValue(-8, 20);
    assert !engine.HasValue(-1, 10);
    var found, score := engine.Lookup(-1);
    assert found && score == 30;
    var removed, removedSlot := engine.Delete(-8);
    assert removed && engine.TableValid() && engine.documentCount == 1;
    found, score := engine.Lookup(-8);
    assert !found;
    engine.Put(-8, 40);
    assert engine.TableValid() && engine.documentCount == 2;
    assert engine.HasValue(-1, 30) && engine.HasValue(-8, 40);
    found, score := engine.Lookup(-8);
    assert found && score == 40;
  }

  method {:verify false} Main() {
    var growth := new Engine(0, 0);
    var growthId1, growthDocs1 := growth.AddQuery(0, 100, 2);
    var growthId2, growthDocs2 := growth.AddQuery(0, 100, 2);
    var growthId3, growthDocs3 := growth.AddQuery(0, 100, 2);
    expect growthId1 == 1 && growthId2 == 2 && growthId3 == 3;
    expect growthDocs1 == [] && growthDocs2 == [] && growthDocs3 == [];
    var engine := new Engine(1, 8);
    engine.Seed(1, 10);
    engine.Seed(2, 20);
    engine.Seed(3, 30);
    expect engine.documentCount == 3;
    var queryId, initial := engine.AddQuery(0, 100, 2);
    expect |initial| == 2;
    var result := engine.Change(1, true, 10, true, 40);
    expect result.docId == 1 && result.hasOld && result.oldScore == 10 && result.hasNew && result.newScore == 40;
    expect result.matchedOld == [queryId] && result.matchedNew == [];
    expect result.retrievals == [Retrieval(3, 30, queryId)];
    result := engine.Change(4, false, 0, true, 5);
    expect result.docId == 4 && !result.hasOld && result.hasNew && result.newScore == 5;
    expect result.matchedOld == [] && result.matchedNew == [queryId];
    expect result.evictions == [Eviction(queryId, 3)];
    result := engine.Change(4, true, 5, true, 5);
    expect result.docId == 4 && result.hasOld && result.oldScore == 5 && result.hasNew && result.newScore == 5;
    expect result.matchedOld == [queryId] && result.matchedNew == [queryId];
    engine.RemoveQuery(queryId);
    result := engine.Change(4, true, 5, false, 0);
    expect result.docId == 4 && result.hasOld && result.oldScore == 5 && !result.hasNew;
    expect result.matchedOld == [] && result.matchedNew == [];
    var deferredId := engine.AddQueryDeferred(0, 100, 2);
    var secondId := engine.AddQueryDeferred(0, 100, 2);
    var started, batchNumber, pendingDocs := engine.BeginRetrieval();
    expect started && batchNumber == 1 && pendingDocs == [2, 3];
    result := engine.ChangeDeferred(2, true, 20, true, 25);
    expect result.docId == 2 && result.hasOld && result.oldScore == 20 && result.hasNew && result.newScore == 25;
    expect result.retrievals == [] && engine.retrievalWorker.processing.count == 1;
    var thirdId := engine.AddQueryDeferred(0, 100, 2);
    var completed := engine.FinishRetrieval([LoadedDocument(2, 20), LoadedDocument(3, 30)]);
    expect completed == [RetrievedDocument(3, 30, [deferredId, secondId])];
    started, batchNumber, pendingDocs := engine.BeginRetrieval();
    expect started && batchNumber == 2 && pendingDocs == [2, 3];
    completed := engine.FinishRetrieval([LoadedDocument(2, 25), LoadedDocument(3, 30)]);
    expect completed == [RetrievedDocument(2, 25, [thirdId]), RetrievedDocument(3, 30, [thirdId])];
    var external := new Engine(0, 1);
    external.SeedExternal(1, 10);
    external.SeedExternal(2, 20);
    var externalId := external.AddQueryDeferred(0, 100, 1);
    started, batchNumber, pendingDocs := external.BeginRetrieval();
    expect started && pendingDocs == [1];
    completed := external.FinishRetrieval([LoadedDocument(1, 10)]);
    expect completed == [RetrievedDocument(1, 10, [externalId])];
    result := external.ChangeDeferredExternal(1, true, 10, false, 0);
    expect result.docId == 1 && result.hasOld && result.oldScore == 10 && !result.hasNew;
    expect result.matchedOld == [externalId] && external.documentCount == 0;
    started, batchNumber, pendingDocs := external.BeginRetrieval();
    expect started && pendingDocs == [2];
    completed := external.FinishRetrieval([LoadedDocument(2, 20)]);
    expect completed == [RetrievedDocument(2, 20, [externalId])];
    var negativeIds := new Engine(1, 1);
    negativeIds.Seed(-1, -10);
    negativeIds.Seed(-2, -20);
    negativeIds.Seed(3, 30);
    var foundNegative, negativeScore := negativeIds.Lookup(-1);
    expect foundNegative && negativeScore == -10;
    foundNegative, negativeScore := negativeIds.Lookup(-2);
    expect foundNegative && negativeScore == -20;
    foundNegative, negativeScore := negativeIds.Lookup(3);
    expect foundNegative && negativeScore == 30;
    negativeIds.Put(-1, -11);
    expect negativeIds.documentCount == 3;
    foundNegative, negativeScore := negativeIds.Lookup(-1);
    expect foundNegative && negativeScore == -11;
    negativeIds.Put(-3, -30);
    expect negativeIds.documentCount == 4;
    foundNegative, negativeScore := negativeIds.Lookup(-3);
    expect foundNegative && negativeScore == -30;
    var removed, removedSlot := negativeIds.Delete(-2);
    expect removed && removedSlot < negativeIds.slots.Length && negativeIds.documentCount == 3;
    foundNegative, negativeScore := negativeIds.Lookup(-2);
    expect !foundNegative;
    var countBeforeMissingDelete := negativeIds.documentCount;
    removed, removedSlot := negativeIds.Delete(99);
    expect !removed && negativeIds.documentCount == countBeforeMissingDelete;
    var collisions := new Engine(4, 1);
    collisions.Put(8, 80);
    collisions.Put(17, 170);
    collisions.Put(26, 260);
    removed, removedSlot := collisions.Delete(8);
    expect removed && removedSlot == 8;
    var foundCollision, collisionScore := collisions.Lookup(26);
    expect foundCollision && collisionScore == 260;
    var foundSlot, slot, reusable := collisions.Find(35);
    expect !foundSlot && reusable && slot == 8;
    collisions.Put(35, 350);
    foundCollision, collisionScore := collisions.Lookup(17);
    expect foundCollision && collisionScore == 170;
    foundCollision, collisionScore := collisions.Lookup(35);
    expect foundCollision && collisionScore == 350;

    var full := new Engine(1, 1);
    full.keys[0], full.values[0], full.slots[0] := 0, 10, 1;
    full.keys[1], full.values[1], full.slots[1] := 1, 20, 1;
    full.keys[2], full.values[2], full.slots[2] := 2, 30, 1;
    full.documentCount := 3;
    foundSlot, slot, reusable := full.Find(3);
    expect !foundSlot && !reusable;
    full.Put(3, 40);
    expect full.documentCount == 4;
    foundCollision, collisionScore := full.Lookup(0);
    expect foundCollision && collisionScore == 10;
    foundCollision, collisionScore := full.Lookup(1);
    expect foundCollision && collisionScore == 20;
    foundCollision, collisionScore := full.Lookup(2);
    expect foundCollision && collisionScore == 30;
    foundCollision, collisionScore := full.Lookup(3);
    expect foundCollision && collisionScore == 40;
    print "engine smoke passed\n";
  }
}