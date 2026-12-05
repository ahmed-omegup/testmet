include "DocsTreapRemove.dfy"

module FastDocsTreap refines FastDocsTreapRemove {
  class DocsTreap ... {
    method {:isolate_assertions} Rank(score: int, hasId: bool, id: int) returns (rank: nat)
      requires this.Valid()
      ensures rank == ViewRank(ViewOf(old(this.root)), score, hasId, id)
      ensures rank == EntriesBeforeRank(ViewEntries(ViewOf(old(this.root))), score, hasId, id)
    {
      ghost var originalView := ViewOf(this.root);
      GlobalViewEntriesSorted(this.root);
      ViewRankEntries(originalView, score, hasId, id);
      var node := this.root;
      rank := 0;
      while node != null
        decreases Size(node)
        invariant rank + ViewRank(ViewOf(node), score, hasId, id) ==
          ViewRank(originalView, score, hasId, id)
        invariant node == null || this.GlobalInvariant(node)
        invariant node == null || this.GlobalSorted(node)
      {
        GlobalSizeDecomposition(node);
        assert node.size > Size(node.left) && node.size > Size(node.right);
        assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        reveal ViewOf();
        assert ViewOf(node) == node.view;
        reveal ViewRank();
        if score < node.score {
          assert ViewRank(ViewOf(node), score, hasId, id) == ViewRank(ViewOf(node.left), score, hasId, id);
          node := node.left;
        } else if score > node.score {
          assert ViewRank(ViewOf(node), score, hasId, id) ==
            ViewSize(ViewOf(node.left)) + |node.ids[..node.count]| + ViewRank(ViewOf(node.right), score, hasId, id);
          rank := rank + Size(node.left) + node.count;
          GlobalSizeView(node.left);
          assert |node.ids[..node.count]| == node.count;
          node := node.right;
        } else {
          rank := rank + Size(node.left);
          if hasId {
            var position := node.LowerBound(id);
            IdPrefixCount(node.ids[..node.count], node.count, id, position);
            BucketEntriesBeforeId(node.score, node.ids[..node.count], id, position);
            rank := rank + position;
            GlobalSizeView(node.left);
            assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count],
              node.size, ViewOf(node.left), ViewOf(node.right));
            assert EntriesBeforeRank(BucketEntries(score, node.ids[..node.count]),
              score, hasId, id) == position;
            assert ViewRank(ViewOf(node), score, hasId, id) == Size(node.left) + position;
          } else {
            BucketEntriesLength(score, node.ids[..node.count]);
            assert (forall index ::
              0 <= index < |BucketEntries(score, node.ids[..node.count])| ==>
                !EntryBeforeRank(BucketEntries(score, node.ids[..node.count])[index],
                  score, hasId, id)) by {
              forall index | 0 <= index < |BucketEntries(score, node.ids[..node.count])|
                ensures !EntryBeforeRank(
                  BucketEntries(score, node.ids[..node.count])[index], score, hasId, id)
              {
                BucketEntriesAt(score, node.ids[..node.count], index);
              }
            }
            EntriesBeforeRankNone(BucketEntries(score, node.ids[..node.count]),
              score, hasId, id);
            GlobalSizeView(node.left);
            assert ViewRank(ViewOf(node), score, hasId, id) == Size(node.left);
          }
          return;
        }
      }
    }

    method {:isolate_assertions} CountAtMost(score: int) returns (count: nat)
      requires this.Valid()
      ensures count == ViewCountAtMost(ViewOf(old(this.root)), score)
      ensures count == EntriesAtMost(ViewEntries(ViewOf(old(this.root))), score)
    {
      ghost var originalView := ViewOf(this.root);
      GlobalViewEntriesSorted(this.root);
      ViewCountAtMostEntries(originalView, score);
      var node := this.root;
      count := 0;
      while node != null
        decreases Size(node)
        invariant count + ViewCountAtMost(ViewOf(node), score) == ViewCountAtMost(originalView, score)
        invariant node == null || this.GlobalInvariant(node)
      {
        GlobalSizeDecomposition(node);
        assert node.size > Size(node.left) && node.size > Size(node.right);
        assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        reveal ViewCountAtMost();
        if score < node.score {
          assert ViewCountAtMost(ViewOf(node), score) == ViewCountAtMost(ViewOf(node.left), score);
          node := node.left;
        } else {
          assert ViewCountAtMost(ViewOf(node), score) ==
            ViewSize(ViewOf(node.left)) + |node.ids[..node.count]| + ViewCountAtMost(ViewOf(node.right), score);
          count := count + Size(node.left) + node.count;
          GlobalSizeView(node.left);
          assert |node.ids[..node.count]| == node.count;
          node := node.right;
        }
      }
    }

    method CollectRangeAt(node: DocNode?, minScore: int, maxScore: int, limit: nat)
      returns (ids: seq<int>)
      requires this.GlobalInvariant(node) && this.GlobalSorted(node)
      decreases Size(node)
      ensures ids == ViewRangePrefix(ViewOf(node), minScore, maxScore, limit)
    {
      if node == null {
        ids := [];
        return;
      }
      GlobalSizeDecomposition(node);

      var leftIds: seq<int> := [];
      if minScore < node.score {
        assert Size(node.left) < Size(node);
        leftIds := this.CollectRangeAt(node.left, minScore, maxScore, limit);
      }
      if |leftIds| >= limit {
        ids := leftIds;
        return;
      }

      var bucketIds: seq<int> := [];
      if minScore <= node.score <= maxScore {
        var available := limit - |leftIds|;
        var bucketCount := if available < node.count then available else node.count;
        bucketIds := node.ids[..bucketCount];
        TakeIdsPrefix(node.ids[..node.count], available);
        assert bucketIds == TakeIds(node.ids[..node.count], available);
      }
      var used := |leftIds| + |bucketIds|;
      if used >= limit {
        ids := leftIds + bucketIds;
        return;
      }

      var rightIds: seq<int> := [];
      if node.score < maxScore {
        assert Size(node.right) < Size(node);
        rightIds := this.CollectRangeAt(node.right, minScore, maxScore, limit - used);
      }
      ids := leftIds + bucketIds + rightIds;
    }

    method CollectRange(minScore: int, maxScore: int, limit: nat) returns (ids: seq<int>)
      requires this.Valid()
      ensures ids == ViewRangePrefix(ViewOf(old(this.root)), minScore, maxScore, limit)
      ensures ids == TakeIds(RangeIds(ViewEntries(ViewOf(old(this.root))), minScore, maxScore), limit)
      ensures |ids| <= limit
    {
      ids := this.CollectRangeAt(this.root, minScore, maxScore, limit);
      ViewRangePrefixBound(ViewOf(this.root), minScore, maxScore, limit);
      ViewRangePrefixIsTake(ViewOf(this.root), minScore, maxScore, limit);
      GlobalViewEntriesSorted(this.root);
      ViewRangeIdsSemantics(ViewOf(this.root), minScore, maxScore);
    }

    method {:isolate_assertions} GetAtRank(rank: nat) returns (found: bool, score: int, id: int)
      requires this.Valid()
      ensures ViewSelect(ViewOf(old(this.root)), rank) ==
        (if found then Selected(score, id) else NoSelection)
      ensures found <==> rank < Size(old(this.root))
      ensures found ==> (score, id) in ViewPairs(ViewOf(old(this.root)))
      ensures found ==> (rank < |ViewEntries(ViewOf(old(this.root)))| &&
        ViewEntries(ViewOf(old(this.root)))[rank] == (score, id))
      ensures EntriesSorted(ViewEntries(ViewOf(old(this.root))))
    {
      ghost var originalView := ViewOf(this.root);
      GlobalSizeView(this.root);
      ViewEntriesLength(originalView);
      GlobalViewEntriesSorted(this.root);
      var node := this.root;
      var remaining: nat := rank;
      found, score, id := false, 0, 0;
      while node != null
        decreases Size(node)
        invariant ViewSelect(ViewOf(node), remaining) == ViewSelect(originalView, rank)
        invariant node == null || this.GlobalInvariant(node)
      {
        GlobalSizeDecomposition(node);
        assert node.size > Size(node.left) && node.size > Size(node.right);
        assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        reveal ViewOf();
        assert ViewOf(node) == node.view;
        reveal ViewSelect();
        var leftSize := Size(node.left);
        if remaining < leftSize {
          GlobalSizeView(node.left);
          assert ViewSelect(ViewOf(node), remaining) == ViewSelect(ViewOf(node.left), remaining);
          node := node.left;
        } else if remaining < leftSize + node.count {
          found, score, id := true, node.score, node.ids[remaining - leftSize];
          GlobalSizeView(node.left);
          assert node.count == |node.ids[..node.count]|;
          assert ViewSelect(ViewOf(node), remaining) == Selected(score, id);
          ViewSelectBound(originalView, rank);
          ViewSelectPairs(originalView, rank);
          ViewSelectEntries(originalView, rank);
          assert ViewEntries(originalView)[rank] == (score, id);
          return;
        } else {
          assert remaining >= leftSize + node.count;
          assert remaining - (leftSize + node.count) >= 0;
          var reduced: nat := remaining - (leftSize + node.count);
          remaining := reduced;
          GlobalSizeView(node.left);
          assert node.count == |node.ids[..node.count]|;
          assert ViewSelect(ViewOf(node), remaining + leftSize + node.count) ==
            ViewSelect(ViewOf(node.right), remaining);
          node := node.right;
        }
      }
      assert ViewSelect(ViewOf(node), remaining) == NoSelection;
      ViewSelectBound(originalView, rank);
    }
  }
}
