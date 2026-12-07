include "ServicePlugins.dfy"
include "Engine.dfy"

module FastServiceBootstrap {
  import opened FastServicePlugins
  import opened FastEngine
  import opened FastIndexes
  import opened FastIndexSpec

  ghost function SnapshotPairs(documents: seq<SnapshotDocument>): set<(int, int)> {
    set doc: SnapshotDocument | doc in documents :: (doc.score, doc.id)
  }

  method {:isolate_assertions} Initialize(source: SnapshotSource, queryCapacity: nat)
      returns (snapshot: SnapshotResult, engine: Engine?)
    requires source.Valid()
    modifies source.Repr
    ensures snapshot.SnapshotError? ==> engine == null && snapshot.message != ""
    ensures snapshot.SnapshotOk? ==> engine != null &&
      engine.TableValid() && engine.ranges.docs.Valid() && engine.TableIndexConsistent()
    ensures snapshot.SnapshotOk? ==>
      PairsOf(engine.ranges.docs.Entries()) == SnapshotPairs(snapshot.documents)
    ensures snapshot.SnapshotOk? ==> UniqueDocumentIds(snapshot.documents)
  {
    snapshot := source.ReadSnapshot();
    if snapshot.SnapshotError? {
      engine := null;
      return;
    }

    var documents := snapshot.documents;
    var current := new Engine(|documents|, queryCapacity);
    var i: nat := 0;
    while i < |documents|
      invariant i <= |documents| && UniqueDocumentIds(documents)
      invariant current.TableValid() && current.ranges.docs.Valid()
      invariant current.TableIndexConsistent()
      invariant current !in current.ranges.docs.Repr &&
        current.ranges !in current.ranges.docs.Repr
      invariant current.keys !in current.ranges.docs.Repr &&
        current.values !in current.ranges.docs.Repr &&
        current.slots !in current.ranges.docs.Repr
      invariant PairsOf(current.ranges.docs.Entries()) == SnapshotPairs(documents[..i])
      invariant fresh(current) && fresh(current.keys) && fresh(current.values) &&
        fresh(current.slots) && fresh(current.ranges.docs.Repr)
      decreases |documents| - i
    {
      var doc := documents[i];
      assert forall pair: (int, int) :: pair in SnapshotPairs(documents[..i]) ==>
        pair.1 != doc.id;
      current.TableIndexConsistentExcludesAbsentId(doc.id);
      current.Seed(doc.id, doc.score);
      assert SnapshotPairs(documents[..i + 1]) ==
        SnapshotPairs(documents[..i]) + {(doc.score, doc.id)};
      i := i + 1;
    }
    engine := current;
  }
}
