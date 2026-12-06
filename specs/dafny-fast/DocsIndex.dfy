include "Indexes.dfy"
include "treaps/DocsTreap.dfy"

// Treap-backed implementation of DocIndex.
module FastDocsIndex {
  import opened FastIndexes
  import opened FastIndexSpec
  import T = FastDocsTreap

  lemma BucketEntriesMembers(score: int, ids: seq<int>)
    ensures forall pair: (int, int) :: pair in T.BucketEntries(score, ids) <==>
      exists id: int :: id in ids && pair == (score, id)
    decreases |ids|
  {
    if |ids| > 0 {
      BucketEntriesMembers(score, ids[1..]);
      forall pair: (int, int)
        ensures pair in T.BucketEntries(score, ids) <==>
          exists id: int :: id in ids && pair == (score, id)
      {
        if pair == (score, ids[0]) {
          assert ids[0] in ids && pair == (score, ids[0]);
        }
        if exists id: int :: id in ids[1..] && pair == (score, id) {
          var id: int :| id in ids[1..] && pair == (score, id);
          assert id in ids;
        }
        if exists id: int :: id in ids && pair == (score, id) {
          var id: int :| id in ids && pair == (score, id);
          if id != ids[0] {
            assert id in ids[1..];
          }
        }
      }
    }
  }

  lemma ViewEntriesAreViewPairs(view: T.TreeView)
    ensures (set pair: (int, int) | pair in T.ViewEntries(view)) == T.ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewEntriesAreViewPairs(left);
      ViewEntriesAreViewPairs(right);
      BucketEntriesMembers(score, ids);
      var entries := T.ViewEntries(view);
      assert entries == T.ViewEntries(left) + T.BucketEntries(score, ids) + T.ViewEntries(right);
      forall pair: (int, int)
        ensures pair in entries <==> pair in T.ViewPairs(view)
      {
        if pair in entries {
          if pair in T.ViewEntries(left) {
            assert pair in T.ViewPairs(left);
          } else if pair in T.ViewEntries(right) {
            assert pair in T.ViewPairs(right);
          } else {
            assert pair in T.BucketEntries(score, ids);
          }
        }
        if pair in T.ViewPairs(view) {
          if pair in T.ViewPairs(left) {
            assert pair in T.ViewEntries(left);
          } else if pair in T.ViewPairs(right) {
            assert pair in T.ViewEntries(right);
          } else {
            assert pair in T.BucketEntries(score, ids);
          }
        }
      }
  }

  class DocsTreapIndex extends DocIndex {
    const treap: T.DocsTreap
    ghost var model: seq<(int, int)>

    ghost function Entries(): seq<(int, int)>
      reads this, Repr
    {
      this.model
    }

    ghost predicate Valid()
      reads this, Repr
      ensures Valid() ==> this in Repr && EntriesSorted(Entries())
    {
      this in Repr && this.treap in Repr &&
      (this.treap.root != null ==> this.treap.root in Repr) &&
      Repr == {this, this.treap} +
        (if this.treap.root == null then {}
         else this.treap.root.owned + {this.treap.root.ids}) &&
      (this.treap.root != null ==> this !in this.treap.root.owned + {this.treap.root.ids}) &&
      this.treap.Valid() &&
      this.model == T.ViewEntries(T.ViewOf(this.treap.root)) &&
      EntriesSorted(this.model)
    }

    constructor()
      ensures Valid() && fresh(Repr) && Entries() == []
    {
      var created := new T.DocsTreap();
      this.treap := created;
      this.model := [];
      this.Repr := {this, created};
      new;
      reveal T.ViewOf();
    }

    method Add(score: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && fresh(Repr - old(Repr))
      ensures PairsOf(Entries()) == PairsOf(old(Entries())) + {(score, id)}
    {
      ghost var before := this.model;
      ViewEntriesAreViewPairs(T.ViewOf(this.treap.root));
      this.treap.Add(score, id);
      this.treap.GlobalViewEntriesSorted(this.treap.root);
      this.Repr := {this, this.treap} +
        (if this.treap.root == null then {}
         else this.treap.root.owned + {this.treap.root.ids});
      this.model := T.ViewEntries(T.ViewOf(this.treap.root));
      ViewEntriesAreViewPairs(T.ViewOf(this.treap.root));
    }

    method Remove(score: int, id: int)
      requires Valid()
      modifies Repr
      ensures Valid() && Repr <= old(Repr)
      ensures PairsOf(Entries()) == PairsOf(old(Entries())) - {(score, id)}
    {
      ViewEntriesAreViewPairs(T.ViewOf(this.treap.root));
      this.treap.Remove(score, id);
      this.treap.GlobalViewEntriesSorted(this.treap.root);
      this.Repr := {this, this.treap} +
        (if this.treap.root == null then {}
         else this.treap.root.owned + {this.treap.root.ids});
      this.model := T.ViewEntries(T.ViewOf(this.treap.root));
      ViewEntriesAreViewPairs(T.ViewOf(this.treap.root));
    }

    method Rank(score: int, hasId: bool, id: int) returns (rank: nat)
      requires Valid()
      ensures rank == EntriesBeforeRank(Entries(), score, hasId, id)
    {
      rank := this.treap.Rank(score, hasId, id);
    }

    method CountAtMost(score: int) returns (count: nat)
      requires Valid()
      ensures count == EntriesAtMost(Entries(), score)
    {
      count := this.treap.CountAtMost(score);
    }

    method CollectRange(minScore: int, maxScore: int, limit: nat) returns (ids: seq<int>)
      requires Valid()
      ensures ids == TakeIds(RangeIds(Entries(), minScore, maxScore), limit)
      ensures |ids| <= limit
    {
      ids := this.treap.CollectRange(minScore, maxScore, limit);
    }

    method GetAtRank(rank: nat) returns (found: bool, score: int, id: int)
      requires Valid()
      ensures found <==> rank < |Entries()|
      ensures found ==> Entries()[rank] == (score, id)
    {
      found, score, id := this.treap.GetAtRank(rank);
      this.treap.GlobalSizeView(this.treap.root);
      T.ViewEntriesLength(T.ViewOf(this.treap.root));
    }
  }
}
