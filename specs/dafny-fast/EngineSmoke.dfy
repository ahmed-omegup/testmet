include "Engine.dfy"

module FastEngineSmoke {
  import opened FastEngine

  method {:verify false} Main() {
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
    print "engine smoke passed\n";
  }
}