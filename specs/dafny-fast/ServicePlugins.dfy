module FastServicePlugins {
  datatype SnapshotDocument = SnapshotDocument(id: int, score: int)
  datatype SnapshotResult = SnapshotOk(documents: seq<SnapshotDocument>) | SnapshotError(message: string)

  ghost predicate UniqueDocumentIds(documents: seq<SnapshotDocument>) {
    forall i: nat, j: nat :: i < j < |documents| ==> documents[i].id != documents[j].id
  }

  // A snapshot is one consistent database view, not a replication checkpoint.
  trait {:termination false} SnapshotSource {
    ghost var Repr: set<object>

    ghost function Snapshot(): seq<SnapshotDocument>
      reads this, Repr

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && UniqueDocumentIds(Snapshot())

    method ReadSnapshot() returns (result: SnapshotResult)
      requires Valid()
      modifies Repr
      ensures Valid()
      ensures result.SnapshotOk? ==> result.documents == Snapshot()
      ensures result.SnapshotOk? ==> Snapshot() == old(Snapshot())
      ensures result.SnapshotError? ==> result.message != ""
  }

  class MemorySnapshotSource extends SnapshotSource {
    const documents: seq<SnapshotDocument>

    constructor(documents: seq<SnapshotDocument>)
      requires UniqueDocumentIds(documents)
      ensures Valid() && Snapshot() == documents && fresh(Repr)
    {
      this.documents := documents;
      this.Repr := {this};
    }

    ghost function Snapshot(): seq<SnapshotDocument>
      reads this, Repr
    {
      documents
    }

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && UniqueDocumentIds(Snapshot())
    {
      Repr == {this} && UniqueDocumentIds(documents)
    }

    method ReadSnapshot() returns (result: SnapshotResult)
      requires Valid()
      modifies Repr
      ensures Valid()
      ensures result.SnapshotOk? ==> result.documents == Snapshot()
      ensures result.SnapshotOk? ==> Snapshot() == old(Snapshot())
      ensures result.SnapshotError? ==> result.message != ""
      ensures result == SnapshotOk(documents)
    {
      result := SnapshotOk(documents);
    }
  }

  class Framework {
    const source: SnapshotSource

    constructor(source: SnapshotSource)
      requires source.Valid()
      ensures this.source == source && this.source.Valid()
      ensures this !in source.Repr
    {
      this.source := source;
    }

    method ReadInitialDocuments() returns (result: SnapshotResult)
      requires this.source.Valid() && this !in this.source.Repr
      modifies this.source.Repr
      ensures this.source.Valid()
      ensures result.SnapshotOk? ==> UniqueDocumentIds(result.documents)
      ensures result.SnapshotOk? ==> result.documents == old(this.source.Snapshot())
      ensures result.SnapshotError? ==> result.message != ""
    {
      result := this.source.ReadSnapshot();
    }
  }

  method MemoryPluginLifecycle()
  {
    var docs := [SnapshotDocument(3, 10), SnapshotDocument(7, 20)];
    var source := new MemorySnapshotSource(docs);
    var direct := source.ReadSnapshot();
    assert direct == SnapshotOk(docs);
    var framework := new Framework(source);
    var result := framework.ReadInitialDocuments();
    assert result.SnapshotOk? ==> result.documents == docs;
  }
}
