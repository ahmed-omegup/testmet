module FastDocsTreap {
  datatype ScoreLimit = Unbounded | Bounded(score: int)
  datatype TreeView = EmptyView | ViewNode(viewScore: int, viewPriority: int, viewIds: seq<int>, viewSize: nat, leftView: TreeView, rightView: TreeView)
  datatype Selection = NoSelection | Selected(score: int, id: int)

  ghost function NatRange(length: nat): set<nat>
  {
    set index: nat | index < length
  }

  lemma NatRangeSize(length: nat)
    ensures |NatRange(length)| == length
  {
    if length > 0 {
      NatRangeSize(length - 1);
      assert NatRange(length) == NatRange(length - 1) + {length - 1};
    }
  }

  lemma IdPrefixCount(ids: seq<int>, count: nat, id: int, position: nat)
    requires count <= |ids| && position <= count
    requires forall index: nat :: index < position ==> ids[index] < id
    requires forall index: nat :: position <= index < count ==> id <= ids[index]
    ensures |set index: nat | index < count && ids[index] < id| == position
  {
    assert (set index: nat | index < count && ids[index] < id) == NatRange(position) by {
      forall index: nat
        ensures index in (set candidate: nat | candidate < count && ids[candidate] < id) <==>
          index in NatRange(position)
      {
        if index < position {
          assert index < count;
          assert ids[index] < id;
        } else if index < count {
          assert position <= index < count;
          assert id <= ids[index];
          assert !(ids[index] < id);
        }
      }
    }
    NatRangeSize(position);
  }

  ghost function ViewOf(node: DocNode?): TreeView
    reads node
  {
    if node == null then EmptyView else node.view
  }

  ghost function ViewSize(view: TreeView): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(_, _, ids, _, left, right) => |ids| + ViewSize(left) + ViewSize(right)
  }

  ghost function ViewPairs(view: TreeView): set<(int, int)>
    decreases view
  {
    match view
    case EmptyView => {}
    case ViewNode(score, _, ids, _, left, right) =>
      (set id: int | id in ids :: (score, id)) + ViewPairs(left) + ViewPairs(right)
  }

  ghost function BucketEntries(score: int, ids: seq<int>): seq<(int, int)>
    decreases |ids|
  {
    if |ids| == 0 then [] else [(score, ids[0])] + BucketEntries(score, ids[1..])
  }

  ghost function ViewEntries(view: TreeView): seq<(int, int)>
    decreases view
  {
    match view
    case EmptyView => []
    case ViewNode(score, _, ids, _, left, right) =>
      ViewEntries(left) + BucketEntries(score, ids) + ViewEntries(right)
  }

  ghost function RangeIds(entries: seq<(int, int)>, minScore: int, maxScore: int): seq<int>
    decreases |entries|
  {
    if |entries| == 0 then []
    else if minScore <= entries[0].0 <= maxScore then
      [entries[0].1] + RangeIds(entries[1..], minScore, maxScore)
    else
      RangeIds(entries[1..], minScore, maxScore)
  }

  ghost function ViewRangeIds(view: TreeView, minScore: int, maxScore: int): seq<int>
    decreases view
  {
    match view
    case EmptyView => []
    case ViewNode(score, _, ids, _, left, right) =>
      (if minScore < score then ViewRangeIds(left, minScore, maxScore) else []) +
      (if minScore <= score <= maxScore then ids else []) +
      (if score < maxScore then ViewRangeIds(right, minScore, maxScore) else [])
  }

  ghost function TakeIds(ids: seq<int>, limit: nat): seq<int>
    decreases |ids|
  {
    if limit == 0 || |ids| == 0 then []
    else [ids[0]] + TakeIds(ids[1..], limit - 1)
  }

  ghost function ViewRangePrefix(view: TreeView, minScore: int, maxScore: int, limit: nat): seq<int>
    decreases view
  {
    match view
    case EmptyView => []
    case ViewNode(score, _, ids, _, left, right) =>
      var leftIds :=
        if minScore < score then ViewRangePrefix(left, minScore, maxScore, limit) else [];
      if |leftIds| >= limit then leftIds
      else
        var bucketIds :=
          if minScore <= score <= maxScore then TakeIds(ids, limit - |leftIds|) else [];
        var used := |leftIds| + |bucketIds|;
        if used >= limit then leftIds + bucketIds
        else if score < maxScore then
          leftIds + bucketIds + ViewRangePrefix(right, minScore, maxScore, limit - used)
        else leftIds + bucketIds
  }

  lemma ViewRangePrefixBound(view: TreeView, minScore: int, maxScore: int, limit: nat)
    ensures |ViewRangePrefix(view, minScore, maxScore, limit)| <= limit
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      if minScore < score {
        ViewRangePrefixBound(left, minScore, maxScore, limit);
      }
      var leftIds :=
        if minScore < score then ViewRangePrefix(left, minScore, maxScore, limit) else [];
      if |leftIds| < limit {
        var bucketIds :=
          if minScore <= score <= maxScore then TakeIds(ids, limit - |leftIds|) else [];
        if minScore <= score <= maxScore {
          TakeIdsLength(ids, limit - |leftIds|);
        }
        var used := |leftIds| + |bucketIds|;
        if used < limit && score < maxScore {
          ViewRangePrefixBound(right, minScore, maxScore, limit - used);
        }
      }
  }

  lemma TakeIdsLength(ids: seq<int>, limit: nat)
    ensures |TakeIds(ids, limit)| == (if limit < |ids| then limit else |ids|)
    decreases |ids|
  {
    if limit > 0 && |ids| > 0 {
      TakeIdsLength(ids[1..], limit - 1);
    }
  }

  lemma TakeIdsPrefix(ids: seq<int>, limit: nat)
    ensures TakeIds(ids, limit) ==
      ids[..(if limit < |ids| then limit else |ids|)]
    decreases |ids|
  {
    if limit > 0 && |ids| > 0 {
      TakeIdsPrefix(ids[1..], limit - 1);
    }
  }

  lemma TakeIdsAppend(left: seq<int>, right: seq<int>, limit: nat)
    ensures TakeIds(left + right, limit) ==
      (if limit < |left| then TakeIds(left, limit)
       else left + TakeIds(right, limit - |left|))
  {
    TakeIdsPrefix(left + right, limit);
    TakeIdsPrefix(left, limit);
    if limit < |left| {
      assert (if limit < |left + right| then limit else |left + right|) == limit;
      assert (if limit < |left| then limit else |left|) == limit;
      assert (left + right)[..limit] == left[..limit];
    } else {
      TakeIdsPrefix(right, limit - |left|);
      assert |left| <= limit;
      assert (if limit < |left + right| then limit else |left + right|) ==
        |left| + (if limit - |left| < |right| then limit - |left| else |right|);
      assert (left + right)[..(|left| + (if limit - |left| < |right|
        then limit - |left| else |right|))] ==
        left + right[..(if limit - |left| < |right| then limit - |left| else |right|)];
    }
  }

  lemma ViewRangePrefixIsTake(view: TreeView, minScore: int, maxScore: int, limit: nat)
    ensures ViewRangePrefix(view, minScore, maxScore, limit) ==
      TakeIds(ViewRangeIds(view, minScore, maxScore), limit)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      var leftRange := if minScore < score then ViewRangeIds(left, minScore, maxScore) else [];
      var bucket := if minScore <= score <= maxScore then ids else [];
      var rightRange := if score < maxScore then ViewRangeIds(right, minScore, maxScore) else [];
      var leftIds := if minScore < score then ViewRangePrefix(left, minScore, maxScore, limit) else [];
      if minScore < score {
        ViewRangePrefixIsTake(left, minScore, maxScore, limit);
      }
      assert leftIds == TakeIds(leftRange, limit);
      TakeIdsLength(leftRange, limit);
      TakeIdsAppend(leftRange, bucket + rightRange, limit);
      assert ViewRangeIds(view, minScore, maxScore) == leftRange + bucket + rightRange;
      assert leftRange + bucket + rightRange == leftRange + (bucket + rightRange);
      if |leftIds| >= limit {
        assert |leftRange| >= limit;
        if limit == |leftRange| {
          TakeIdsPrefix(leftRange, limit);
          assert leftIds == leftRange;
          assert TakeIds(bucket + rightRange, 0) == [];
        }
        assert TakeIds(leftRange + bucket + rightRange, limit) == leftIds;
      } else {
        assert |leftRange| < limit;
        TakeIdsPrefix(leftRange, limit);
        assert leftIds == leftRange;
        var remaining := limit - |leftIds|;
        var bucketIds := if minScore <= score <= maxScore then TakeIds(ids, remaining) else [];
        assert bucketIds == TakeIds(bucket, remaining);
        TakeIdsLength(bucket, remaining);
        TakeIdsAppend(bucket, rightRange, remaining);
        if |leftIds| + |bucketIds| >= limit {
          assert |bucket| >= remaining;
          if |bucket| == remaining {
            TakeIdsPrefix(bucket, remaining);
            assert bucketIds == bucket;
          }
        } else {
          assert |bucket| < remaining;
          TakeIdsPrefix(bucket, remaining);
          assert bucketIds == bucket;
          if score < maxScore {
            ViewRangePrefixIsTake(right, minScore, maxScore, limit - |leftIds| - |bucketIds|);
          }
        }
      }
  }

  lemma RangeIdsAppend(left: seq<(int, int)>, right: seq<(int, int)>,
      minScore: int, maxScore: int)
    ensures RangeIds(left + right, minScore, maxScore) ==
      RangeIds(left, minScore, maxScore) + RangeIds(right, minScore, maxScore)
    decreases |left|
  {
    if |left| > 0 {
      RangeIdsAppend(left[1..], right, minScore, maxScore);
      assert (left + right)[0] == left[0];
      assert (left + right)[1..] == left[1..] + right;
      reveal RangeIds();
    } else {
      assert left == [];
      assert left + right == right;
    }
  }

  lemma RangeIdsNoneBelow(entries: seq<(int, int)>, minScore: int, maxScore: int)
    requires EntriesScoresLess(entries, minScore)
    ensures RangeIds(entries, minScore, maxScore) == []
    decreases |entries|
  {
    if |entries| > 0 {
      RangeIdsNoneBelow(entries[1..], minScore, maxScore);
      reveal RangeIds();
    }
  }

  lemma RangeIdsNoneAbove(entries: seq<(int, int)>, minScore: int, maxScore: int)
    requires EntriesScoresGreater(entries, maxScore)
    ensures RangeIds(entries, minScore, maxScore) == []
    decreases |entries|
  {
    if |entries| > 0 {
      RangeIdsNoneAbove(entries[1..], minScore, maxScore);
      reveal RangeIds();
    }
  }

  lemma RangeIdsBucket(score: int, ids: seq<int>, minScore: int, maxScore: int)
    ensures RangeIds(BucketEntries(score, ids), minScore, maxScore) ==
      (if minScore <= score <= maxScore then ids else [])
    decreases |ids|
  {
    if |ids| > 0 {
      RangeIdsBucket(score, ids[1..], minScore, maxScore);
      reveal RangeIds();
      reveal BucketEntries();
    }
  }

  lemma ViewRangeIdsSemantics(view: TreeView, minScore: int, maxScore: int)
    requires ViewBST(view)
    ensures ViewRangeIds(view, minScore, maxScore) ==
      RangeIds(ViewEntries(view), minScore, maxScore)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewBSTNodeChildren(score, 0, ids, 0, left, right);
      ViewRangeIdsSemantics(left, minScore, maxScore);
      ViewRangeIdsSemantics(right, minScore, maxScore);
      RangeIdsAppend(ViewEntries(left), BucketEntries(score, ids), minScore, maxScore);
      RangeIdsAppend(ViewEntries(left) + BucketEntries(score, ids),
        ViewEntries(right), minScore, maxScore);
      RangeIdsBucket(score, ids, minScore, maxScore);
      if minScore >= score {
        ViewEntriesScoresLess(left, score);
        assert score <= minScore;
        RangeIdsNoneBelow(ViewEntries(left), minScore, maxScore);
      }
      if score >= maxScore {
        ViewEntriesScoresGreater(right, score);
        assert maxScore <= score;
        RangeIdsNoneAbove(ViewEntries(right), minScore, maxScore);
      }
      reveal ViewRangeIds();
  }

  ghost predicate EntryLess(left: (int, int), right: (int, int))
  {
    left.0 < right.0 || (left.0 == right.0 && left.1 < right.1)
  }

  ghost predicate EntriesSorted(entries: seq<(int, int)>)
  {
    forall left, right :: 0 <= left < right < |entries| ==>
      EntryLess(entries[left], entries[right])
  }

  ghost predicate EntriesBefore(left: seq<(int, int)>, right: seq<(int, int)>)
  {
    forall leftIndex, rightIndex ::
      0 <= leftIndex < |left| && 0 <= rightIndex < |right| ==>
        EntryLess(left[leftIndex], right[rightIndex])
  }

  ghost predicate EntriesScoresLess(entries: seq<(int, int)>, score: int)
  {
    forall index :: 0 <= index < |entries| ==> entries[index].0 < score
  }

  ghost predicate EntriesScoresAtMost(entries: seq<(int, int)>, score: int)
  {
    forall index :: 0 <= index < |entries| ==> entries[index].0 <= score
  }

  ghost predicate EntriesScoresGreater(entries: seq<(int, int)>, score: int)
  {
    forall index :: 0 <= index < |entries| ==> score < entries[index].0
  }

  ghost predicate ViewBucketsSorted(view: TreeView)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(_, _, ids, _, left, right) =>
      ViewIdsSorted(ids) && ViewBucketsSorted(left) && ViewBucketsSorted(right)
  }

  ghost function EntriesAtMost(entries: seq<(int, int)>, score: int): nat
    decreases |entries|
  {
    if |entries| == 0 then 0 else
      (if entries[0].0 <= score then 1 else 0) + EntriesAtMost(entries[1..], score)
  }

  ghost function EntryBeforeRank(entry: (int, int), score: int, hasId: bool, id: int): bool
  {
    entry.0 < score || (hasId && entry.0 == score && entry.1 < id)
  }

  ghost function EntriesBeforeRank(entries: seq<(int, int)>, score: int, hasId: bool, id: int): nat
    decreases |entries|
  {
    if |entries| == 0 then 0 else
      (if EntryBeforeRank(entries[0], score, hasId, id) then 1 else 0) +
        EntriesBeforeRank(entries[1..], score, hasId, id)
  }

  lemma EntriesBeforeRankDecompose(entries: seq<(int, int)>, score: int, hasId: bool, id: int)
    requires |entries| > 0
    ensures EntriesBeforeRank(entries, score, hasId, id) ==
      (if EntryBeforeRank(entries[0], score, hasId, id) then 1 else 0) +
        EntriesBeforeRank(entries[1..], score, hasId, id)
  {
    reveal EntriesBeforeRank();
  }

  lemma EntriesBeforeRankAppend(left: seq<(int, int)>, right: seq<(int, int)>,
      score: int, hasId: bool, id: int)
    ensures EntriesBeforeRank(left + right, score, hasId, id) ==
      EntriesBeforeRank(left, score, hasId, id) +
        EntriesBeforeRank(right, score, hasId, id)
    decreases |left|
  {
    if |left| > 0 {
      EntriesBeforeRankAppend(left[1..], right, score, hasId, id);
      assert (left + right)[0] == left[0];
      assert (left + right)[1..] == left[1..] + right;
      EntriesBeforeRankDecompose(left + right, score, hasId, id);
      EntriesBeforeRankDecompose(left, score, hasId, id);
      assert EntriesBeforeRank(left + right, score, hasId, id) ==
        (if EntryBeforeRank(left[0], score, hasId, id) then 1 else 0) +
          EntriesBeforeRank(left[1..] + right, score, hasId, id);
      assert EntriesBeforeRank(left[1..] + right, score, hasId, id) ==
        EntriesBeforeRank(left[1..], score, hasId, id) +
          EntriesBeforeRank(right, score, hasId, id);
      assert EntriesBeforeRank(left, score, hasId, id) ==
        (if EntryBeforeRank(left[0], score, hasId, id) then 1 else 0) +
          EntriesBeforeRank(left[1..], score, hasId, id);
      calc {
        EntriesBeforeRank(left + right, score, hasId, id);
        == (if EntryBeforeRank(left[0], score, hasId, id) then 1 else 0) +
          (EntriesBeforeRank(left[1..], score, hasId, id) +
            EntriesBeforeRank(right, score, hasId, id));
        == ((if EntryBeforeRank(left[0], score, hasId, id) then 1 else 0) +
          EntriesBeforeRank(left[1..], score, hasId, id)) +
          EntriesBeforeRank(right, score, hasId, id);
        == EntriesBeforeRank(left, score, hasId, id) +
          EntriesBeforeRank(right, score, hasId, id);
      }
    } else {
      assert left == [];
      reveal EntriesBeforeRank();
      assert EntriesBeforeRank(left, score, hasId, id) == 0;
      assert left + right == right;
      assert EntriesBeforeRank(left + right, score, hasId, id) ==
        EntriesBeforeRank(right, score, hasId, id);
    }
  }

  lemma EntriesBeforeRankAll(entries: seq<(int, int)>, score: int, hasId: bool, id: int)
    requires forall index :: 0 <= index < |entries| ==>
      EntryBeforeRank(entries[index], score, hasId, id)
    ensures EntriesBeforeRank(entries, score, hasId, id) == |entries|
    decreases |entries|
  {
    if |entries| > 0 {
      EntriesBeforeRankAll(entries[1..], score, hasId, id);
      EntriesBeforeRankDecompose(entries, score, hasId, id);
    }
  }

  lemma EntriesBeforeRankNone(entries: seq<(int, int)>, score: int, hasId: bool, id: int)
    requires forall index :: 0 <= index < |entries| ==>
      !EntryBeforeRank(entries[index], score, hasId, id)
    ensures EntriesBeforeRank(entries, score, hasId, id) == 0
    decreases |entries|
  {
    if |entries| > 0 {
      EntriesBeforeRankNone(entries[1..], score, hasId, id);
      EntriesBeforeRankDecompose(entries, score, hasId, id);
    }
  }

  lemma EntriesBeforeRankPosition(entries: seq<(int, int)>, score: int,
      hasId: bool, id: int, position: nat)
    requires position <= |entries|
    requires forall index :: 0 <= index < position ==>
      EntryBeforeRank(entries[index], score, hasId, id)
    requires forall index :: position <= index < |entries| ==>
      !EntryBeforeRank(entries[index], score, hasId, id)
    ensures EntriesBeforeRank(entries, score, hasId, id) == position
    decreases |entries|
  {
    if |entries| > 0 {
      if position == 0 {
        EntriesBeforeRankPosition(entries[1..], score, hasId, id, 0);
      } else {
        EntriesBeforeRankPosition(entries[1..], score, hasId, id, position - 1);
      }
      EntriesBeforeRankDecompose(entries, score, hasId, id);
    }
  }

  lemma BucketEntriesBeforeId(score: int, ids: seq<int>, id: int, position: nat)
    requires ViewIdsSorted(ids)
    requires position <= |ids|
    requires forall index :: 0 <= index < position ==> ids[index] < id
    requires forall index :: position <= index < |ids| ==> id <= ids[index]
    ensures EntriesBeforeRank(BucketEntries(score, ids), score, true, id) == position
    ensures |set index: nat | index < |ids| && ids[index] < id| == position
  {
    BucketEntriesLength(score, ids);
    forall index | 0 <= index < |BucketEntries(score, ids)|
      ensures EntryBeforeRank(BucketEntries(score, ids)[index], score, true, id) <==>
        index < position
    {
      BucketEntriesAt(score, ids, index);
      if index < position {
        assert ids[index] < id;
      } else {
        assert position <= index < |ids|;
        assert id <= ids[index];
        assert !(ids[index] < id);
      }
    }
    EntriesBeforeRankPosition(BucketEntries(score, ids), score, true, id, position);
    IdPrefixCount(ids, |ids|, id, position);
  }

  lemma EntriesAtMostDecompose(entries: seq<(int, int)>, score: int)
    requires |entries| > 0
    ensures EntriesAtMost(entries, score) ==
      (if entries[0].0 <= score then 1 else 0) +
        EntriesAtMost(entries[1..], score)
  {
    reveal EntriesAtMost();
  }

  lemma EntriesAtMostAppend(left: seq<(int, int)>, right: seq<(int, int)>, score: int)
    ensures EntriesAtMost(left + right, score) ==
      EntriesAtMost(left, score) + EntriesAtMost(right, score)
    decreases |left|
  {
    if |left| > 0 {
      EntriesAtMostAppend(left[1..], right, score);
      assert (left + right)[0] == left[0];
      assert (left + right)[1..] == left[1..] + right;
      EntriesAtMostDecompose(left + right, score);
      EntriesAtMostDecompose(left, score);
      assert EntriesAtMost(left + right, score) ==
        (if left[0].0 <= score then 1 else 0) +
          EntriesAtMost(left[1..] + right, score);
      assert EntriesAtMost(left[1..] + right, score) ==
        EntriesAtMost(left[1..], score) + EntriesAtMost(right, score);
      assert EntriesAtMost(left, score) ==
        (if left[0].0 <= score then 1 else 0) +
          EntriesAtMost(left[1..], score);
      assert EntriesAtMost(left + right, score) ==
        EntriesAtMost(left, score) + EntriesAtMost(right, score);
    } else {
      assert left == [];
      assert left + right == right;
      assert EntriesAtMost(left, score) == 0;
      assert EntriesAtMost(left + right, score) == EntriesAtMost(right, score);
    }
  }

  lemma EntriesAtMostAll(entries: seq<(int, int)>, score: int)
    requires EntriesScoresAtMost(entries, score)
    ensures EntriesAtMost(entries, score) == |entries|
    decreases |entries|
  {
    if |entries| > 0 {
      EntriesAtMostAll(entries[1..], score);
    }
  }

  lemma EntriesAtMostNone(entries: seq<(int, int)>, score: int)
    requires EntriesScoresGreater(entries, score)
    ensures EntriesAtMost(entries, score) == 0
    decreases |entries|
  {
    if |entries| > 0 {
      EntriesAtMostNone(entries[1..], score);
    }
  }

  lemma EntriesSortedAppend(left: seq<(int, int)>, right: seq<(int, int)>)
    requires EntriesSorted(left) && EntriesSorted(right) && EntriesBefore(left, right)
    ensures EntriesSorted(left + right)
  {
    forall i, j | 0 <= i < j < |left + right|
      ensures EntryLess((left + right)[i], (left + right)[j])
    {
      if j < |left| {
        assert EntryLess(left[i], left[j]);
      } else if i < |left| {
        assert EntryLess(left[i], right[j - |left|]);
      } else {
        assert EntryLess(right[i - |left|], right[j - |left|]);
      }
    }
  }

  lemma BucketEntriesSorted(score: int, ids: seq<int>)
    requires ViewIdsSorted(ids)
    ensures EntriesSorted(BucketEntries(score, ids))
    decreases |ids|
  {
    if |ids| > 0 {
      BucketEntriesSorted(score, ids[1..]);
      BucketEntriesLength(score, ids[1..]);
      assert EntriesSorted([(score, ids[0])]);
      assert EntriesBefore([(score, ids[0])], BucketEntries(score, ids[1..])) by {
        forall i, j | 0 <= i < 1 && 0 <= j < |BucketEntries(score, ids[1..])|
          ensures EntryLess([(score, ids[0])][i], BucketEntries(score, ids[1..])[j])
        {
          BucketEntriesAt(score, ids[1..], j);
          assert j + 1 < |ids|;
          assert ids[0] < ids[j + 1];
        }
      }
      EntriesSortedAppend([(score, ids[0])], BucketEntries(score, ids[1..]));
    }
  }

  lemma BucketEntriesScoresLess(score: int, ids: seq<int>, bound: int)
    requires score < bound
    ensures EntriesScoresLess(BucketEntries(score, ids), bound)
    decreases |ids|
  {
    if |ids| > 0 {
      BucketEntriesScoresLess(score, ids[1..], bound);
      BucketEntriesLength(score, ids[1..]);
      forall index | 0 <= index < |BucketEntries(score, ids)|
        ensures BucketEntries(score, ids)[index].0 < bound
      {
        if index == 0 {
        } else {
          assert index - 1 < |BucketEntries(score, ids[1..])|;
          assert BucketEntries(score, ids)[index] ==
            BucketEntries(score, ids[1..])[index - 1];
        }
      }
    }
  }

  lemma BucketEntriesScoresGreater(score: int, ids: seq<int>, bound: int)
    requires bound < score
    ensures EntriesScoresGreater(BucketEntries(score, ids), bound)
    decreases |ids|
  {
    if |ids| > 0 {
      BucketEntriesScoresGreater(score, ids[1..], bound);
      BucketEntriesLength(score, ids[1..]);
      forall index | 0 <= index < |BucketEntries(score, ids)|
        ensures bound < BucketEntries(score, ids)[index].0
      {
        BucketEntriesAt(score, ids, index);
        assert BucketEntries(score, ids)[index].0 == score;
      }
    }
  }

  lemma ViewEntriesScoresLess(view: TreeView, score: int)
    requires ViewAllLess(view, score)
    ensures EntriesScoresLess(ViewEntries(view), score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewEntriesScoresLess(left, score);
      ViewEntriesScoresLess(right, score);
      BucketEntriesScoresLess(nodeScore, ids, score);
      ViewEntriesLength(left);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(right);
      reveal ViewAllLess();
      assert nodeScore < score;
      forall index | 0 <= index < |ViewEntries(view)|
        ensures ViewEntries(view)[index].0 < score
      {
        var leftEntries := ViewEntries(left);
        var bucket := BucketEntries(nodeScore, ids);
        var rightEntries := ViewEntries(right);
        if index < |leftEntries| {
          assert ViewEntries(view)[index] == leftEntries[index];
        } else if index < |leftEntries| + |bucket| {
          assert ViewEntries(view)[index] == bucket[index - |leftEntries|];
        } else {
          assert ViewEntries(view)[index] ==
            rightEntries[index - |leftEntries| - |bucket|];
        }
      }
  }

  lemma ViewEntriesScoresGreater(view: TreeView, score: int)
    requires ViewAllGreater(view, score)
    ensures EntriesScoresGreater(ViewEntries(view), score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewEntriesScoresGreater(left, score);
      ViewEntriesScoresGreater(right, score);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(left);
      ViewEntriesLength(right);
      BucketEntriesScoresGreater(nodeScore, ids, score);
      reveal ViewAllGreater();
      assert score < nodeScore;
      forall index | 0 <= index < |ViewEntries(view)|
        ensures score < ViewEntries(view)[index].0
      {
        var leftEntries := ViewEntries(left);
        var bucket := BucketEntries(nodeScore, ids);
        var rightEntries := ViewEntries(right);
        if index < |leftEntries| {
          assert ViewEntries(view)[index] == leftEntries[index];
          assert score < leftEntries[index].0;
        } else if index < |leftEntries| + |bucket| {
          assert ViewEntries(view)[index] == bucket[index - |leftEntries|];
          assert score < bucket[index - |leftEntries|].0;
        } else {
          assert ViewEntries(view)[index] ==
            rightEntries[index - |leftEntries| - |bucket|];
          assert score < rightEntries[index - |leftEntries| - |bucket|].0;
        }
      }
  }

  lemma ViewEntriesSorted(view: TreeView)
    requires ViewBST(view) && ViewBucketsSorted(view)
    ensures EntriesSorted(ViewEntries(view))
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewBSTNodeChildren(score, 0, ids, 0, left, right);
      reveal ViewBucketsSorted();
      ViewEntriesSorted(left);
      ViewEntriesSorted(right);
      BucketEntriesSorted(score, ids);
      ViewEntriesScoresLess(left, score);
      ViewEntriesScoresGreater(right, score);
      BucketEntriesLength(score, ids);
      ViewEntriesLength(left);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(score, ids);
      var rightEntries := ViewEntries(right);
      assert EntriesBefore(leftEntries, bucket) by {
        forall i, j | 0 <= i < |leftEntries| && 0 <= j < |bucket|
          ensures EntryLess(leftEntries[i], bucket[j])
        {
          BucketEntriesAt(score, ids, j);
          assert leftEntries[i].0 < score;
        }
      }
      EntriesSortedAppend(leftEntries, bucket);
      var prefix := leftEntries + bucket;
      assert EntriesScoresAtMost(prefix, score) by {
        forall index | 0 <= index < |prefix|
          ensures prefix[index].0 <= score
        {
          if index < |leftEntries| {
            assert leftEntries[index].0 < score;
          } else {
            BucketEntriesAt(score, ids, index - |leftEntries|);
          }
        }
      }
      assert EntriesBefore(prefix, rightEntries) by {
        forall i, j | 0 <= i < |prefix| && 0 <= j < |rightEntries|
          ensures EntryLess(prefix[i], rightEntries[j])
        {
          if i < |leftEntries| {
            assert prefix[i] == leftEntries[i];
            assert leftEntries[i].0 < score;
          } else {
            assert prefix[i] == bucket[i - |leftEntries|];
            BucketEntriesAt(score, ids, i - |leftEntries|);
            assert prefix[i].0 == score;
          }
          assert score < rightEntries[j].0;
        }
      }
      EntriesSortedAppend(prefix, rightEntries);
  }

  lemma BucketEntriesLength(score: int, ids: seq<int>)
    ensures |BucketEntries(score, ids)| == |ids|
    decreases |ids|
  {
    if |ids| > 0 {
      BucketEntriesLength(score, ids[1..]);
    }
  }

  lemma BucketEntriesAt(score: int, ids: seq<int>, index: nat)
    requires index < |ids|
    requires index < |BucketEntries(score, ids)|
    ensures BucketEntries(score, ids)[index] == (score, ids[index])
    decreases |ids|
  {
    if index == 0 {
    } else {
      BucketEntriesAt(score, ids[1..], index - 1);
    }
  }

  lemma ViewEntriesLength(view: TreeView)
    ensures |ViewEntries(view)| == ViewSize(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewEntriesLength(left);
      BucketEntriesLength(score, ids);
      ViewEntriesLength(right);
  }

  lemma ViewSelectEntries(view: TreeView, rank: nat)
    requires rank < ViewSize(view)
    requires rank < |ViewEntries(view)|
    ensures ViewSelect(view, rank) ==
      Selected(ViewEntries(view)[rank].0, ViewEntries(view)[rank].1)
    decreases view
  {
    ViewEntriesLength(view);
    match view
    case EmptyView =>
    case ViewNode(score, _, ids, _, left, right) =>
      ViewEntriesLength(left);
      BucketEntriesLength(score, ids);
      if rank < ViewSize(left) {
        ViewSelectEntries(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        BucketEntriesAt(score, ids, rank - ViewSize(left));
      } else {
        ViewSelectEntries(right, rank - ViewSize(left) - |ids|);
      }
  }

  ghost function ViewRank(view: TreeView, score: int, hasId: bool, id: int): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if score < nodeScore then
        ViewRank(left, score, hasId, id)
      else if score > nodeScore then
        ViewSize(left) + |ids| + ViewRank(right, score, hasId, id)
      else
        ViewSize(left) + EntriesBeforeRank(BucketEntries(score, ids), score, hasId, id)
  }

  lemma ViewRankEntries(view: TreeView, score: int, hasId: bool, id: int)
    requires ViewBST(view) && ViewBucketsSorted(view)
    ensures ViewRank(view, score, hasId, id) ==
      EntriesBeforeRank(ViewEntries(view), score, hasId, id)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewBSTNodeChildren(nodeScore, 0, ids, 0, left, right);
      reveal ViewBucketsSorted();
      ViewRankEntries(left, score, hasId, id);
      ViewRankEntries(right, score, hasId, id);
      ViewEntriesLength(left);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(nodeScore, ids);
      var rightEntries := ViewEntries(right);
      EntriesBeforeRankAppend(leftEntries, bucket, score, hasId, id);
      EntriesBeforeRankAppend(leftEntries + bucket, rightEntries, score, hasId, id);
      if score < nodeScore {
        ViewEntriesScoresGreater(right, nodeScore);
        BucketEntriesScoresGreater(nodeScore, ids, score);
        EntriesBeforeRankNone(bucket, score, hasId, id);
        EntriesBeforeRankNone(rightEntries, score, hasId, id);
        assert ViewRank(view, score, hasId, id) == ViewRank(left, score, hasId, id);
      } else if score > nodeScore {
        ViewEntriesScoresLess(left, nodeScore);
        BucketEntriesScoresLess(nodeScore, ids, score);
        assert (forall index :: 0 <= index < |leftEntries| ==>
          EntryBeforeRank(leftEntries[index], score, hasId, id)) by {
          forall index | 0 <= index < |leftEntries|
            ensures EntryBeforeRank(leftEntries[index], score, hasId, id)
          {
            assert leftEntries[index].0 < nodeScore;
            assert nodeScore < score;
          }
        }
        EntriesBeforeRankAll(leftEntries, score, hasId, id);
        assert (forall index :: 0 <= index < |bucket| ==>
          EntryBeforeRank(bucket[index], score, hasId, id)) by {
          forall index | 0 <= index < |bucket|
            ensures EntryBeforeRank(bucket[index], score, hasId, id)
          {
            BucketEntriesAt(nodeScore, ids, index);
            assert nodeScore < score;
          }
        }
        EntriesBeforeRankAll(bucket, score, hasId, id);
        assert ViewRank(view, score, hasId, id) ==
          ViewSize(left) + |ids| + ViewRank(right, score, hasId, id);
      } else {
        ViewEntriesScoresLess(left, nodeScore);
        ViewEntriesScoresGreater(right, nodeScore);
        EntriesBeforeRankAll(leftEntries, score, hasId, id);
        EntriesBeforeRankNone(rightEntries, score, hasId, id);
        if !hasId {
          assert (forall index :: 0 <= index < |bucket| ==>
            !EntryBeforeRank(bucket[index], score, hasId, id)) by {
            forall index | 0 <= index < |bucket|
              ensures !EntryBeforeRank(bucket[index], score, hasId, id)
            {
              BucketEntriesAt(nodeScore, ids, index);
            }
          }
          EntriesBeforeRankNone(bucket, score, hasId, id);
        }
        assert ViewRank(view, score, hasId, id) ==
          ViewSize(left) + EntriesBeforeRank(bucket, score, hasId, id);
      }
  }

  ghost function ViewCountAtMost(view: TreeView, score: int): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if score < nodeScore then
        ViewCountAtMost(left, score)
      else
        ViewSize(left) + |ids| + ViewCountAtMost(right, score)
  }

  lemma ViewCountAtMostEntries(view: TreeView, score: int)
    requires ViewBST(view)
    ensures ViewCountAtMost(view, score) == EntriesAtMost(ViewEntries(view), score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      ViewBSTNodeChildren(nodeScore, 0, ids, 0, left, right);
      ViewCountAtMostEntries(left, score);
      ViewCountAtMostEntries(right, score);
      ViewEntriesLength(left);
      BucketEntriesLength(nodeScore, ids);
      ViewEntriesLength(right);
      var leftEntries := ViewEntries(left);
      var bucket := BucketEntries(nodeScore, ids);
      var rightEntries := ViewEntries(right);
      EntriesAtMostAppend(leftEntries, bucket, score);
      EntriesAtMostAppend(leftEntries + bucket, rightEntries, score);
      if score < nodeScore {
        ViewEntriesScoresGreater(right, nodeScore);
        BucketEntriesScoresGreater(nodeScore, ids, score);
        assert EntriesScoresGreater(bucket, score);
        assert EntriesScoresGreater(rightEntries, score);
        EntriesAtMostNone(bucket, score);
        EntriesAtMostNone(rightEntries, score);
        assert ViewCountAtMost(view, score) == ViewCountAtMost(left, score);
      } else {
        ViewEntriesScoresLess(left, nodeScore);
        assert EntriesScoresAtMost(leftEntries, score) by {
          forall index | 0 <= index < |leftEntries|
            ensures leftEntries[index].0 <= score
          {
            assert leftEntries[index].0 < nodeScore;
            assert nodeScore <= score;
          }
        }
        assert EntriesScoresAtMost(bucket, score) by {
          forall index | 0 <= index < |bucket|
            ensures bucket[index].0 <= score
          {
            BucketEntriesAt(nodeScore, ids, index);
            assert nodeScore <= score;
          }
        }
        EntriesAtMostAll(leftEntries, score);
        EntriesAtMostAll(bucket, score);
        assert ViewCountAtMost(view, score) ==
          ViewSize(left) + |ids| + ViewCountAtMost(right, score);
      }
  }

  ghost function ViewSelect(view: TreeView, rank: nat): Selection
    decreases view
  {
    match view
    case EmptyView => NoSelection
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if rank < ViewSize(left) then
        ViewSelect(left, rank)
      else if rank < ViewSize(left) + |ids| then
        Selected(nodeScore, ids[rank - ViewSize(left)])
      else
        ViewSelect(right, rank - ViewSize(left) - |ids|)
  }

  lemma ViewSelectBound(view: TreeView, rank: nat)
    ensures (ViewSelect(view, rank) != NoSelection) <==> rank < ViewSize(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, ids, _, left, right) =>
      if rank < ViewSize(left) {
        ViewSelectBound(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        assert ViewSelect(view, rank) != NoSelection;
        assert rank < ViewSize(view);
      } else {
        var remainder := rank - ViewSize(left) - |ids|;
        assert rank >= ViewSize(left) + |ids|;
        ViewSelectBound(right, remainder);
      }
  }

  lemma ViewSelectPairs(view: TreeView, rank: nat)
    ensures forall score: int, id: int ::
      ViewSelect(view, rank) == Selected(score, id) ==> (score, id) in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(nodeScore, _, ids, _, left, right) =>
      if rank < ViewSize(left) {
        ViewSelectPairs(left, rank);
      } else if rank < ViewSize(left) + |ids| {
        assert ViewSelect(view, rank) == Selected(nodeScore, ids[rank - ViewSize(left)]);
        assert (nodeScore, ids[rank - ViewSize(left)]) in ViewPairs(view);
      } else {
        var remainder := rank - ViewSize(left) - |ids|;
        ViewSelectPairs(right, remainder);
      }
  }

  ghost function ViewNodeCount(view: TreeView): nat
    decreases view
  {
    match view
    case EmptyView => 0
    case ViewNode(_, _, _, _, left, right) => 1 + ViewNodeCount(left) + ViewNodeCount(right)
  }

  ghost predicate ViewIdsSorted(ids: seq<int>) {
    forall left, right :: 0 <= left < right < |ids| ==> ids[left] < ids[right]
  }

  ghost predicate ViewAllLess(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, _, _, left, right) =>
      score < bound && ViewAllLess(left, bound) && ViewAllLess(right, bound)
  }

  ghost predicate ViewAllGreater(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, _, _, left, right) =>
      bound < score && ViewAllGreater(left, bound) && ViewAllGreater(right, bound)
  }

  lemma ViewLessExcludes(view: TreeView, bound: int, score: int, id: int)
    requires ViewAllLess(view, bound) && score >= bound
    ensures (score, id) !in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, _, _, left, right) =>
      ViewLessExcludes(left, bound, score, id);
      ViewLessExcludes(right, bound, score, id);
  }

  lemma ViewGreaterExcludes(view: TreeView, bound: int, score: int, id: int)
    requires ViewAllGreater(view, bound) && score <= bound
    ensures (score, id) !in ViewPairs(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, _, _, _, left, right) =>
      ViewGreaterExcludes(left, bound, score, id);
      ViewGreaterExcludes(right, bound, score, id);
  }

  lemma ViewAllLessChildren(view: TreeView, bound: int)
    requires ViewAllLess(view, bound)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewAllLess(left, bound) && ViewAllLess(right, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllLess();
      assert ViewAllLess(left, bound) && ViewAllLess(right, bound);
      ViewAllLessChildren(left, bound);
      ViewAllLessChildren(right, bound);
  }

  lemma ViewAllGreaterChildren(view: TreeView, bound: int)
    requires ViewAllGreater(view, bound)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewAllGreater(left, bound) && ViewAllGreater(right, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewAllGreater();
      assert ViewAllGreater(left, bound) && ViewAllGreater(right, bound);
      ViewAllGreaterChildren(left, bound);
      ViewAllGreaterChildren(right, bound);
  }

  ghost predicate ViewBST(view: TreeView)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, _, _, left, right) =>
      ViewBST(left) && ViewBST(right) &&
      ViewAllLess(left, score) && ViewAllGreater(right, score)
  }

  lemma ViewShapeImpliesAllLess(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, bound: int)
    requires ViewShape(view, lower, Bounded(bound))
    ensures ViewAllLess(view, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert score < bound;
      ScoreUpperRelaxed(score, bound);
      ViewShapeRelaxUpper(left, lower, Bounded(score), Bounded(bound));
      ViewShapeImpliesAllLess(left, lower, Bounded(score), bound);
      ViewShapeImpliesAllLess(right, Bounded(score), Bounded(bound), bound);
  }

  lemma ViewShapeImpliesAllGreater(view: TreeView, lower: int, lowerLimit: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, Bounded(lower), upper)
    ensures ViewAllGreater(view, lower)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert lower < score;
      ScoreLowerRelaxed(lower, score);
      ViewShapeRelaxLower(right, Bounded(score), upper, Bounded(lower));
      ViewShapeImpliesAllGreater(left, lower, Bounded(lower), Bounded(score));
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma ViewShapeImpliesBST(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures ViewBST(view)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      ViewShapeChildren(view, lower, upper);
      ViewShapeImpliesBST(left, lower, Bounded(score));
      ViewShapeImpliesBST(right, Bounded(score), upper);
      ViewShapeImpliesAllLess(left, lower, Bounded(score), score);
      ViewShapeImpliesAllGreater(right, score, Bounded(score), upper);
  }

  lemma ViewBSTChildren(view: TreeView)
    requires ViewBST(view)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewBST(left) && ViewBST(right) &&
        ViewAllLess(left, score) && ViewAllGreater(right, score)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewBST();
      assert ViewBST(left) && ViewBST(right);
      ViewBSTChildren(left);
      ViewBSTChildren(right);
  }

  lemma ViewBSTNodeChildren(score: int, priority: int, ids: seq<int>, size: nat,
      left: TreeView, right: TreeView)
    requires ViewBST(ViewNode(score, priority, ids, size, left, right))
    ensures ViewBST(left) && ViewBST(right)
    ensures ViewAllLess(left, score) && ViewAllGreater(right, score)
  {
    reveal ViewBST();
    assert ViewBST(left) && ViewBST(right);
    assert ViewAllLess(left, score) && ViewAllGreater(right, score);
  }

  lemma ViewAllGreaterRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllGreater(view, oldBound)
    requires newBound <= oldBound
    ensures ViewAllGreater(view, newBound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert newBound < score;
      ViewAllGreaterRelax(left, oldBound, newBound);
      ViewAllGreaterRelax(right, oldBound, newBound);
  }

  lemma ViewAllLessRelax(view: TreeView, oldBound: int, newBound: int)
    requires ViewAllLess(view, oldBound)
    requires oldBound <= newBound
    ensures ViewAllLess(view, newBound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert score < newBound;
      ViewAllLessRelax(left, oldBound, newBound);
      ViewAllLessRelax(right, oldBound, newBound);
  }

  ghost predicate LowerRelaxed(original: ScoreLimit, relaxed: ScoreLimit) {
    match original
    case Unbounded => relaxed.Unbounded?
    case Bounded(bound) => relaxed.Unbounded? || (relaxed.Bounded? && relaxed.score <= bound)
  }

  ghost predicate UpperRelaxed(original: ScoreLimit, relaxed: ScoreLimit) {
    match original
    case Unbounded => relaxed.Unbounded?
    case Bounded(bound) => relaxed.Unbounded? || (relaxed.Bounded? && bound <= relaxed.score)
  }

  lemma SplitLowerRelaxed(lower: ScoreLimit, split: int)
    requires AboveLower(split, lower)
    ensures LowerRelaxed(Bounded(split), lower)
  {
    match lower
    case Unbounded =>
    case Bounded(bound) => assert bound <= split;
  }

  lemma SplitUpperRelaxed(split: int, upper: ScoreLimit)
    requires BelowUpper(split, upper)
    ensures UpperRelaxed(Bounded(split), upper)
  {
    match upper
    case Unbounded =>
    case Bounded(bound) => assert split <= bound;
  }

  lemma ScoreLowerRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures LowerRelaxed(Bounded(larger), Bounded(smaller))
  {
    assert smaller <= larger;
  }

  lemma ScoreUpperRelaxed(smaller: int, larger: int)
    requires smaller < larger
    ensures UpperRelaxed(Bounded(smaller), Bounded(larger))
  {
    assert smaller <= larger;
  }

  ghost predicate ViewShape(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, ids, size, left, right) =>
      |ids| > 0 && ViewIdsSorted(ids) &&
      size == |ids| + ViewSize(left) + ViewSize(right) &&
      AboveLower(score, lower) && BelowUpper(score, upper) &&
      ViewShape(left, lower, Bounded(score)) &&
      ViewShape(right, Bounded(score), upper)
  }

  lemma ViewShapeChildren(view: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(view, lower, upper)
    ensures match view
      case EmptyView => true
      case ViewNode(score, _, _, _, left, right) =>
        ViewShape(left, lower, Bounded(score)) && ViewShape(right, Bounded(score), upper)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      reveal ViewShape();
      assert ViewShape(left, lower, Bounded(score));
      assert ViewShape(right, Bounded(score), upper);
      ViewShapeChildren(left, lower, Bounded(score));
      ViewShapeChildren(right, Bounded(score), upper);
  }

  lemma ViewShapeNodeChildren(score: int, priority: int, ids: seq<int>, size: nat,
      left: TreeView, right: TreeView, lower: ScoreLimit, upper: ScoreLimit)
    requires ViewShape(ViewNode(score, priority, ids, size, left, right), lower, upper)
    ensures ViewShape(left, lower, Bounded(score))
    ensures ViewShape(right, Bounded(score), upper)
  {
    reveal ViewShape();
    assert ViewShape(left, lower, Bounded(score));
    assert ViewShape(right, Bounded(score), upper);
  }

  ghost predicate ViewHeap(view: TreeView)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, left, right) =>
      (match left case EmptyView => true case ViewNode(_, childPriority, _, _, _, _) => childPriority <= priority) &&
      (match right case EmptyView => true case ViewNode(_, childPriority, _, _, _, _) => childPriority <= priority) &&
      ViewHeap(left) && ViewHeap(right)
  }

  ghost predicate ViewRootAtMost(view: TreeView, bound: int) {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, _, _) => priority <= bound
  }

  ghost predicate ViewAllPrioritiesAtMost(view: TreeView, bound: int)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(_, priority, _, _, left, right) =>
      priority <= bound &&
      ViewAllPrioritiesAtMost(left, bound) && ViewAllPrioritiesAtMost(right, bound)
  }

  lemma ViewHeapImpliesPriorityBound(view: TreeView, bound: int)
    requires ViewHeap(view)
    requires ViewRootAtMost(view, bound)
    ensures ViewAllPrioritiesAtMost(view, bound)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(_, priority, _, _, left, right) =>
      reveal ViewHeap();
      assert priority <= bound;
      if left != EmptyView {
        assert ViewRootAtMost(left, priority);
        ViewHeapImpliesPriorityBound(left, bound);
      }
      if right != EmptyView {
        assert ViewRootAtMost(right, priority);
        ViewHeapImpliesPriorityBound(right, bound);
      }
  }

  lemma ViewJoinPreservesHeap(leftView: TreeView, rightView: TreeView)
    requires ViewHeap(leftView) && ViewHeap(rightView)
    ensures ViewHeap(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesHeap(leftRight, rightView);
          ViewHeapImpliesPriorityBound(leftRight, leftPriority);
          ViewHeapImpliesPriorityBound(rightView, leftPriority);
          reveal ViewHeap();
          assert ViewHeap(ViewJoin(leftRight, rightView));
        } else {
          ViewJoinPreservesHeap(leftView, rightLeft);
          ViewHeapImpliesPriorityBound(leftView, rightPriority);
          ViewHeapImpliesPriorityBound(rightLeft, rightPriority);
          reveal ViewHeap();
          assert ViewHeap(ViewJoin(leftView, rightLeft));
        }
  }

  ghost function ViewJoin(leftView: TreeView, rightView: TreeView): TreeView
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView => rightView
    case ViewNode(leftScore, leftPriority, leftIds, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView => leftView
      case ViewNode(rightScore, rightPriority, rightIds, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority then
          var joinedRight := ViewJoin(leftRight, rightView);
          ViewNode(leftScore, leftPriority, leftIds,
            |leftIds| + ViewSize(leftLeft) + ViewSize(joinedRight),
            leftLeft, joinedRight)
        else
          var joinedLeft := ViewJoin(leftView, rightLeft);
          ViewNode(rightScore, rightPriority, rightIds,
            |rightIds| + ViewSize(joinedLeft) + ViewSize(rightRight),
            joinedLeft, rightRight)
  }

  lemma ViewJoinPreservesPairs(leftView: TreeView, rightView: TreeView)
    ensures ViewPairs(ViewJoin(leftView, rightView)) == ViewPairs(leftView) + ViewPairs(rightView)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, _, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, _) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesPairs(leftRight, rightView);
        } else {
          ViewJoinPreservesPairs(leftView, rightLeft);
        }
  }

  lemma ViewJoinPreservesAllLess(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllLess(leftView, bound) && ViewAllLess(rightView, bound)
    ensures ViewAllLess(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllLess(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllLess(leftView, rightLeft, bound);
        }
  }

  lemma ViewJoinPreservesAllGreater(leftView: TreeView, rightView: TreeView, bound: int)
    requires ViewAllGreater(leftView, bound) && ViewAllGreater(rightView, bound)
    ensures ViewAllGreater(ViewJoin(leftView, rightView), bound)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesAllGreater(leftRight, rightView, bound);
        } else {
          ViewJoinPreservesAllGreater(leftView, rightLeft, bound);
        }
  }

  lemma ViewJoinPreservesBST(leftView: TreeView, rightView: TreeView, split: int)
    requires ViewBST(leftView) && ViewBST(rightView)
    requires ViewAllLess(leftView, split) && ViewAllGreater(rightView, split)
    ensures ViewBST(ViewJoin(leftView, rightView))
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
      ViewBSTChildren(rightView);
    case ViewNode(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight) =>
      match rightView
      case EmptyView =>
        ViewBSTChildren(leftView);
      case ViewNode(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight) =>
        if leftPriority > rightPriority {
          ViewBSTNodeChildren(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight);
          ViewBSTNodeChildren(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight);
          ViewJoinPreservesBST(leftRight, rightView, split);
          ViewBSTChildren(leftView);
          ViewAllGreaterRelax(rightView, split, leftScore);
          ViewJoinPreservesAllGreater(leftRight, rightView, leftScore);
        } else {
          ViewBSTNodeChildren(leftScore, leftPriority, leftIds, leftSize, leftLeft, leftRight);
          ViewBSTNodeChildren(rightScore, rightPriority, rightIds, rightSize, rightLeft, rightRight);
          ViewJoinPreservesBST(leftView, rightLeft, split);
          ViewBSTChildren(rightView);
          ViewAllLessRelax(leftView, split, rightScore);
          ViewJoinPreservesAllLess(leftView, rightLeft, rightScore);
        }
  }

  lemma ViewShapeRelaxLower(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires LowerRelaxed(lower, relaxed)
    ensures ViewShape(view, relaxed, upper)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert AboveLower(score, relaxed);
      ViewShapeRelaxLower(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxLower(right, Bounded(score), upper, relaxed);
  }

  lemma ViewShapeRelaxUpper(view: TreeView, lower: ScoreLimit, upper: ScoreLimit, relaxed: ScoreLimit)
    requires ViewShape(view, lower, upper)
    requires UpperRelaxed(upper, relaxed)
    ensures ViewShape(view, lower, relaxed)
    decreases view
  {
    match view
    case EmptyView =>
    case ViewNode(score, priority, ids, size, left, right) =>
      assert BelowUpper(score, relaxed);
      ViewShapeRelaxUpper(left, lower, Bounded(score), relaxed);
      ViewShapeRelaxUpper(right, Bounded(score), upper, relaxed);
  }

  lemma ViewJoinPreservesSize(leftView: TreeView, rightView: TreeView)
    ensures ViewSize(ViewJoin(leftView, rightView)) == ViewSize(leftView) + ViewSize(rightView)
    decreases ViewNodeCount(leftView) + ViewNodeCount(rightView)
  {
    match leftView
    case EmptyView =>
    case ViewNode(_, leftPriority, _, _, _, leftRight) =>
      match rightView
      case EmptyView =>
      case ViewNode(_, rightPriority, _, _, rightLeft, _) =>
        if leftPriority > rightPriority {
          ViewJoinPreservesSize(leftRight, rightView);
        } else {
          ViewJoinPreservesSize(leftView, rightLeft);
        }
  }

  lemma ViewJoinRewireLeft(score: int, priority: int, ids: seq<int>, leftView: TreeView,
      oldRightView: TreeView, rightView: TreeView)
    requires oldRightView != EmptyView
    requires rightView != EmptyView
    requires priority > (match rightView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids,
      |ids| + ViewSize(leftView) + ViewSize(ViewJoin(oldRightView, rightView)),
      leftView, ViewJoin(oldRightView, rightView)) ==
      ViewJoin(ViewNode(score, priority, ids, 0, leftView, oldRightView), rightView)
  {
    reveal ViewJoin();
  }

  lemma ViewJoinRewireLeftEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires rightView != EmptyView
    requires priority > (match rightView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) ==
      ViewJoin(ViewNode(score, priority, ids, 0, leftView, EmptyView), rightView)
  {
    reveal ViewJoin();
  }

  lemma ViewJoinRewireRight(score: int, priority: int, ids: seq<int>,
      leftView: TreeView, oldRightView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires (match leftView case EmptyView => true case ViewNode(_, p, _, _, _, _) => p <= priority)
    ensures ViewNode(score, priority, ids,
      |ids| + ViewSize(ViewJoin(leftView, oldRightView)) + ViewSize(rightView),
      ViewJoin(leftView, oldRightView), rightView) ==
      ViewJoin(leftView, ViewNode(score, priority, ids, 0, oldRightView, rightView))
  {
    reveal ViewJoin();
    match leftView
    case ViewNode(_, leftPriority, _, _, _, _) =>
      assert leftPriority <= priority;
      assert !(leftPriority > priority);
  }

  lemma ViewJoinRewireRightEmpty(score: int, priority: int, ids: seq<int>, leftView: TreeView, rightView: TreeView)
    requires leftView != EmptyView
    requires priority >= (match leftView case EmptyView => 0 case ViewNode(_, p, _, _, _, _) => p)
    ensures ViewNode(score, priority, ids, |ids| + ViewSize(leftView) + ViewSize(rightView), leftView, rightView) ==
      ViewJoin(leftView, ViewNode(score, priority, ids, 0, EmptyView, rightView))
  {
    reveal ViewJoin();
  }

  ghost predicate AboveLower(score: int, lower: ScoreLimit) {
    match lower
    case Unbounded => true
    case Bounded(bound) => bound < score
  }

  ghost predicate BelowUpper(score: int, upper: ScoreLimit) {
    match upper
    case Unbounded => true
    case Bounded(bound) => score < bound
  }

  lemma DisjointSetExcludes(left: set<object>, right: set<object>, item: object)
    requires left * right == {}
    requires item in left
    ensures item !in right
  {
    if item in right {
      assert item in left * right;
      assert false;
    }
  }

  class DocNode {
    var score: int
    var priority: int
    var ids: array<int>
    var count: nat
    var size: nat
    var left: DocNode?
    var right: DocNode?
    ghost var owned: set<object>
    ghost var localOwned: set<object>
    ghost var created: set<object>
    ghost var view: TreeView

    ghost predicate SortedIds()
      reads this, this.ids
    {
      0 < this.ids.Length && this.count <= this.ids.Length &&
      (forall left, right :: 0 <= left < right < this.count ==> this.ids[left] < this.ids[right])
    }

    constructor(score: int, id: int, priority: int)
      ensures this.score == score && this.priority == priority
      ensures this.count == 1 && this.size == 1
      ensures this.ids.Length == 4
      ensures this.ids[0] == id
      ensures this.SortedIds()
      ensures this.left == null && this.right == null
      ensures this.owned == {this, this.ids}
      ensures this.localOwned == this.owned
      ensures this.created == {}
      ensures this.view == ViewNode(score, priority, [id], 1, EmptyView, EmptyView)
      ensures fresh(this.ids)
    {
      this.score := score;
      this.priority := priority;
      var initialIds := new int[4];
      initialIds[0] := id;
      this.ids := initialIds;
      this.count := 1;
      this.size := 1;
      this.left := null;
      this.right := null;
      this.owned := {this, this.ids};
      this.localOwned := this.owned;
      this.created := {};
      this.view := ViewNode(score, priority, [id], 1, EmptyView, EmptyView);
    }

    method {:isolate_assertions} LowerBound(id: int) returns (position: nat)
      requires this.SortedIds()
      ensures position <= this.count
      ensures forall index :: 0 <= index < position ==> this.ids[index] < id
      ensures forall index :: position <= index < this.count ==> id <= this.ids[index]
    {
      var low := 0;
      var high := this.count;
      while low < high
        invariant 0 <= low <= high <= this.count <= this.ids.Length
        invariant forall index :: 0 <= index < low ==> this.ids[index] < id
        invariant forall index :: high <= index < this.count ==> id <= this.ids[index]
      {
        var mid := (low + high) / 2;
        if this.ids[mid] < id { low := mid + 1; } else { high := mid; }
      }
      position := low;
    }

    method {:isolate_assertions} InsertId(id: int)
      requires this.SortedIds()
      requires this.ids in this.owned
      requires this.ids in this.localOwned
      modifies this`ids, this`count, this`owned, this`localOwned, this`created, this.ids
      ensures this.SortedIds()
      ensures id in this.ids[..this.count]
      ensures forall existing: int :: existing in this.ids[..this.count] <==>
        existing == id || existing in old(this.ids[..this.count])
      ensures this.count == old(this.count) || this.count == old(this.count) + 1
      ensures forall existing :: existing in old(this.ids[..this.count]) ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count) + 1
      ensures this.ids.Length >= old(this.ids.Length)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> this.ids.Length > old(this.ids.Length)
      ensures (id in old(this.ids[..this.count]) || old(this.count) < old(this.ids.Length)) ==> this.ids == old(this.ids)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> fresh(this.ids)
      ensures this.localOwned == old(this.localOwned) + this.created
      ensures this.owned == old(this.owned) + this.created
      ensures this.ids in this.localOwned
      ensures (forall obj :: obj in this.created ==> fresh(obj))
    {
      ghost var before := this.ids[..this.count];
      ghost var oldArray := this.ids;
      ghost var oldOwned := this.owned;
      ghost var oldLocalOwned := this.localOwned;
      this.created := {};
      var position := this.LowerBound(id);
      if position < this.count && this.ids[position] == id {
        assert this.SortedIds();
        assert this.ids == old(this.ids);
        assert this.owned == old(this.owned);
        assert this.localOwned == old(this.localOwned);
        assert this.created == {};
        return;
      }
      assert forall index :: 0 <= index < position ==> this.ids[index] < id;
      assert forall index :: position <= index < this.count ==> id < this.ids[index];
      var target := this.ids;
      var grows := this.count == this.ids.Length;
      if grows {
        var activeCount := this.count;
        var oldIds := this.ids;
        var expanded := new int[2 * oldIds.Length];
        var copyIndex := 0;
        while copyIndex < activeCount
          modifies expanded
          invariant 0 <= copyIndex <= activeCount <= oldIds.Length
          invariant oldIds[..activeCount] == before
          invariant expanded[..copyIndex] == before[..copyIndex]
        {
          expanded[copyIndex] := oldIds[copyIndex];
          copyIndex := copyIndex + 1;
        }
        this.ids := expanded;
        target := expanded;
      }
      assert target[..this.count] == before;
      assert this.count < target.Length;
      var index := this.count;
      while index > position
        invariant position <= index <= this.count
        invariant this.count == |before| && this.count < target.Length
        invariant target[..position] == before[..position]
        invariant forall offset :: position <= offset < index ==> target[offset] == before[offset]
        invariant forall offset :: index < offset <= this.count ==> target[offset] == before[offset - 1]
        invariant forall offset :: 0 <= offset < position ==> before[offset] < id
        invariant forall offset :: position <= offset < this.count ==> id < before[offset]
      {
        assert target[index - 1] == before[index - 1];
        target[index] := target[index - 1];
        index := index - 1;
      }
      assert forall offset :: position < offset <= this.count ==> target[offset] == before[offset - 1];
      target[position] := id;
      this.ids := target;
      if grows {
        assert oldArray in oldOwned;
        assert fresh(target);
        this.localOwned := oldLocalOwned + {target};
        this.owned := oldOwned + {target};
        this.created := {target};
        assert target !in oldOwned;
      } else {
        assert target == oldArray;
        this.owned := oldOwned;
        this.localOwned := oldLocalOwned;
        this.created := {};
      }
      assert this.ids == target;
      assert oldArray == old(this.ids);
      assert oldOwned == old(this.owned);
      assert this.owned == oldOwned + this.created;
      assert forall obj :: obj in this.created ==> fresh(obj);
      this.count := this.count + 1;
      assert this.SortedIds() by {
        forall left, right | 0 <= left < right < this.count
          ensures this.ids[left] < this.ids[right]
        {
          if right < position {
            assert this.ids[left] == before[left];
            assert this.ids[right] == before[right];
          } else if left == position {
            assert this.ids[left] == id;
            assert id < before[right - 1];
            assert this.ids[right] == before[right - 1];
          } else if right == position {
            assert this.ids[right] == id;
            assert before[left] < id;
            assert this.ids[left] == before[left];
          } else if left < position {
            assert this.ids[left] == before[left];
            assert this.ids[right] == before[right - 1];
            assert before[left] < id;
            assert id < before[right - 1];
          } else {
            assert this.ids[left] == before[left - 1];
            assert this.ids[right] == before[right - 1];
          }
        }
      }
      assert forall existing :: existing in before ==> existing in this.ids[..this.count] by {
        forall existing | existing in before
          ensures existing in this.ids[..this.count]
        {
          var oldIndex :| 0 <= oldIndex < |before| && before[oldIndex] == existing;
          if oldIndex < position {
            assert 0 <= oldIndex < position;
            assert target[..position] == before[..position];
            assert target[oldIndex] == before[oldIndex];
          } else {
            assert target[oldIndex + 1] == before[oldIndex];
          }
        }
      }
    }

    method {:isolate_assertions} RemoveId(id: int)
      requires this.SortedIds()
      modifies this, this.ids
      ensures this.SortedIds()
      ensures this.count == old(this.count) || this.count + 1 == old(this.count)
      ensures id !in this.ids[..this.count]
      ensures forall existing: int :: existing in this.ids[..this.count] <==>
        existing != id && existing in old(this.ids[..this.count])
      ensures forall existing :: existing in old(this.ids[..this.count]) && existing != id ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count + 1 == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures this.ids == old(this.ids)
      ensures this.score == old(this.score) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.size == old(this.size) && this.view == old(this.view)
      ensures this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
    {
      ghost var before := this.ids[..this.count];
      var position := this.LowerBound(id);
      if position == this.count || this.ids[position] != id {
        assert forall index :: 0 <= index < this.count ==> this.ids[index] != id;
        assert this.SortedIds();
        return;
      }
      var target := this.ids;
      var index := position;
      while index + 1 < this.count
        invariant position <= index < this.count
        invariant this.count == |before| && this.count <= target.Length
        invariant target == this.ids
        invariant this.score == old(this.score) && this.priority == old(this.priority)
        invariant this.left == old(this.left) && this.right == old(this.right)
        invariant this.size == old(this.size) && this.view == old(this.view)
        invariant this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
        invariant forall offset :: 0 <= offset < position ==> target[offset] == before[offset]
        invariant forall offset :: position <= offset < index ==> target[offset] == before[offset + 1]
        invariant forall offset :: index < offset < this.count ==> target[offset] == before[offset]
      {
        target[index] := target[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
      assert this.SortedIds() by {
        forall left, right | 0 <= left < right < this.count
          ensures this.ids[left] < this.ids[right]
        {
          if right < position {
            assert target[left] == before[left];
            assert target[right] == before[right];
          } else if left < position {
            assert target[left] == before[left];
            assert target[right] == before[right + 1];
            assert before[left] < before[position];
            assert before[position] < before[right + 1];
          } else {
            assert target[left] == before[left + 1];
            assert target[right] == before[right + 1];
          }
        }
      }
      assert forall offset :: 0 <= offset < this.count ==> this.ids[offset] != id by {
        forall offset | 0 <= offset < this.count
          ensures this.ids[offset] != id
        {
          if offset < position {
            assert target[offset] == before[offset];
            assert before[offset] < id;
          } else {
            assert target[offset] == before[offset + 1];
            assert id < before[offset + 1];
          }
        }
      }
      assert forall existing :: existing in before && existing != id ==> existing in this.ids[..this.count] by {
        forall existing | existing in before && existing != id
          ensures existing in this.ids[..this.count]
        {
          var oldIndex :| 0 <= oldIndex < |before| && before[oldIndex] == existing;
          if oldIndex < position {
            assert target[oldIndex] == before[oldIndex];
          } else {
            assert position < oldIndex;
            assert target[oldIndex - 1] == before[oldIndex];
          }
        }
      }
    }
  }

  class DocsTreap {
    var root: DocNode?

    constructor()
      ensures this.root == null
      ensures this.Valid()
      ensures this.Footprint() == {}
      ensures ViewPairs(ViewOf(this.root)) == {}
    { this.root := null; }

    function Size(node: DocNode?): nat
      reads node
    {
      if node == null then 0 else node.size
    }

    ghost function Owned(node: DocNode?): set<object>
      reads node
    {
      if node == null then {} else node.owned
    }

    ghost function Footprint(): set<object>
      reads this, this.root
    {
      Owned(this.root)
    }

    ghost predicate Valid()
      reads this, this.root, if this.root == null then {} else this.root.owned + {this.root.ids}
    {
      this !in this.Footprint() &&
      GlobalInvariant(this.root) && GlobalSorted(this.root)
    }

    ghost predicate LocalOwnership(node: DocNode)
      reads node, node.owned + {node.ids}
    {
      node.count > 0 && node.count <= node.ids.Length && node.left != node && node.right != node &&
      node in node.localOwned && node.ids in node.localOwned &&
      node.localOwned <= node.owned &&
      (node.left == null || node.left in node.owned) &&
      (node.right == null || node.right in node.owned) &&
      (node.left == null || node.left.ids in node.owned) &&
      (node.right == null || node.right.ids in node.owned) &&
      Owned(node.left) <= node.owned && Owned(node.right) <= node.owned &&
      node.owned == node.localOwned + Owned(node.left) + Owned(node.right) &&
      node.localOwned * Owned(node.left) == {} &&
      node.localOwned * Owned(node.right) == {} &&
      node !in Owned(node.left) && node.ids !in Owned(node.left) &&
      node !in Owned(node.right) && node.ids !in Owned(node.right) &&
      Owned(node.left) * Owned(node.right) == {} &&
      node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
    }

    ghost predicate TreeStructure(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (LocalOwnership(node) && ViewShape(node.view, lower, upper) &&
       TreeStructure(node.left, lower, Bounded(node.score)) &&
       TreeStructure(node.right, Bounded(node.score), upper))
    }

    lemma OwnedSetMonotone(root: DocNode, child: DocNode, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(root, lower, upper)
      requires child == root.left || child == root.right
      ensures LocalOwnership(child)
    {
      reveal TreeStructure();
      reveal LocalOwnership();
      if root.left == child {
        assert TreeStructure(root.left, lower, Bounded(root.score));
        assert LocalOwnership(child);
      } else {
        assert root.right == child;
        assert TreeStructure(root.right, Bounded(root.score), upper);
        assert LocalOwnership(child);
      }
    }

    ghost predicate TreeSizes(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(node, lower, upper)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (ViewSize(node.view) == node.size &&
       TreeSizes(node.left, lower, Bounded(node.score)) &&
       TreeSizes(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeShape(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      TreeStructure(node, lower, upper) && TreeSizes(node, lower, upper)
    }

    ghost predicate TreeHeap(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      node == null || ViewHeap(node.view)
    }

    ghost predicate GlobalStructure(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (LocalOwnership(node) &&
       node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right)) &&
       ViewBST(node.view) &&
       GlobalStructure(node.left) && GlobalStructure(node.right))
    }

    ghost predicate GlobalSizes(node: DocNode?)
      requires GlobalStructure(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (ViewSize(node.view) == node.size &&
       GlobalSizes(node.left) && GlobalSizes(node.right))
    }

    ghost predicate GlobalHeap(node: DocNode?)
      requires GlobalStructure(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null || (ViewHeap(node.view) && GlobalHeap(node.left) && GlobalHeap(node.right))
    }

    ghost predicate GlobalInvariant(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      GlobalStructure(node) && GlobalSizes(node) && GlobalHeap(node)
    }

    ghost function GlobalFootprint(node: DocNode?): set<object>
      reads node
    {
      if node == null then {} else node.owned
    }

    lemma GlobalChildren(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalInvariant(node.left) && GlobalInvariant(node.right)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        assert GlobalInvariant(node.left);
        assert GlobalInvariant(node.right);
      }
    }

    lemma GlobalSizeView(node: DocNode?)
      requires GlobalInvariant(node)
      ensures ViewSize(ViewOf(node)) == Size(node)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        assert ViewSize(ViewOf(node)) == Size(node);
      }
    }

    lemma GlobalSizeDecomposition(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> node.size == node.count + Size(node.left) + Size(node.right)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal LocalOwnership();
        reveal ViewSize();
        assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        assert node.size == |node.ids[..node.count]| + ViewSize(ViewOf(node.left)) + ViewSize(ViewOf(node.right));
        assert |node.ids[..node.count]| == node.count;
        GlobalSizeView(node.left);
        GlobalSizeView(node.right);
      }
    }

    lemma GlobalChildrenDisjoint(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalFootprint(node.left) * GlobalFootprint(node.right) == {}
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal LocalOwnership();
        assert GlobalFootprint(node.left) * GlobalFootprint(node.right) == {};
      }
    }

    ghost predicate GlobalSorted(node: DocNode?)
      requires GlobalInvariant(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Size(node)
    {
      node == null || (node.SortedIds() && GlobalSorted(node.left) && GlobalSorted(node.right))
    }

    lemma GlobalSortedChildren(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures node != null ==> GlobalSorted(node.left) && GlobalSorted(node.right)
    {
      if node != null {
        reveal GlobalSorted();
      }
    }

    lemma GlobalViewBucketsSorted(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures ViewBucketsSorted(ViewOf(node))
      decreases Size(node)
    {
      if node != null {
        GlobalChildren(node);
        GlobalSortedChildren(node);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal LocalOwnership();
        reveal node.SortedIds();
        assert node.view ==
          ViewNode(node.score, node.priority, node.ids[..node.count], node.size,
            ViewOf(node.left), ViewOf(node.right));
        assert ViewIdsSorted(node.ids[..node.count]) by {
          forall left, right | 0 <= left < right < |node.ids[..node.count]|
            ensures node.ids[..node.count][left] < node.ids[..node.count][right]
          {
            assert 0 <= left < right < node.count;
          }
        }
        GlobalViewBucketsSorted(node.left);
        GlobalViewBucketsSorted(node.right);
        reveal ViewBucketsSorted();
      }
    }

    lemma GlobalViewEntriesSorted(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures ViewBST(ViewOf(node))
      ensures ViewBucketsSorted(ViewOf(node))
      ensures EntriesSorted(ViewEntries(ViewOf(node)))
      decreases Size(node)
    {
      GlobalViewBucketsSorted(node);
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        assert ViewBST(ViewOf(node));
      }
      ViewEntriesSorted(ViewOf(node));
    }

    lemma TreeToGlobal(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
      ensures GlobalInvariant(node) && GlobalSorted(node)
      decreases Owned(node)
    {
      if node != null {
        TreeShapeChildren(node, lower, upper);
        reveal TreeHeap();
        reveal ViewHeap();
        TreeToGlobal(node.left, lower, Bounded(node.score));
        TreeToGlobal(node.right, Bounded(node.score), upper);
        ViewShapeImpliesBST(node.view, lower, upper);
        reveal TreeStructure();
        reveal TreeSizes();
        reveal ViewShape();
        reveal LocalOwnership();
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal GlobalSorted();
      }
    }

    lemma GlobalToTree(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires GlobalInvariant(node) && GlobalSorted(node)
      requires lower.Bounded? ==> ViewAllGreater(ViewOf(node), lower.score)
      requires upper.Bounded? ==> ViewAllLess(ViewOf(node), upper.score)
      ensures TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
      decreases Owned(node)
    {
      if node != null {
        GlobalChildren(node);
        GlobalSortedChildren(node);
        reveal GlobalStructure();
        reveal LocalOwnership();
        ViewBSTNodeChildren(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        if lower.Bounded? { ViewAllGreaterChildren(node.view, lower.score); }
        if upper.Bounded? { ViewAllLessChildren(node.view, upper.score); }
        GlobalToTree(node.left, lower, Bounded(node.score));
        GlobalToTree(node.right, Bounded(node.score), upper);
        reveal TreeStructure();
        reveal TreeSizes();
        reveal TreeShape();
        reveal TreeHeap();
        reveal GlobalInvariant();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal GlobalSorted();
        reveal ViewShape();
        reveal ViewIdsSorted();
        reveal ViewAllGreater();
        reveal ViewAllLess();
      }
    }

    ghost predicate TreeInvariant(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads *
    {
      TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
    }

    lemma TreeShapeChildren(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      ensures node != null ==>
        TreeShape(node.left, lower, Bounded(node.score)) &&
        TreeShape(node.right, Bounded(node.score), upper)
    {
      if node != null {
        reveal TreeShape();
        reveal TreeStructure();
        reveal LocalOwnership();
        reveal ViewShape();
        assert ViewShape(node.view, lower, upper);
        if node.left != null {
          OwnedSetMonotone(node, node.left, lower, upper);
          assert ViewShape(node.left.view, lower, Bounded(node.score));
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeSizes(node.left, lower, Bounded(node.score));
        }
        if node.right != null {
          OwnedSetMonotone(node, node.right, lower, upper);
          assert ViewShape(node.right.view, Bounded(node.score), upper);
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeSizes(node.right, Bounded(node.score), upper);
        }
      }
    }

    ghost function TreeFootprint(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit): set<object>
      reads node
    {
      if node == null then
        {}
      else
        node.owned
    }

    method Pull(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      modifies node
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
      ensures old(node.left != node && node.right != node &&
        ViewSize(ViewOf(node.left)) == Size(node.left) && ViewSize(ViewOf(node.right)) == Size(node.right)) ==>
        node.size == ViewSize(node.view)
    {
      node.size := node.count + Size(node.left) + Size(node.right);
      node.view := ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
    }

    method PullSynced(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      requires ViewSize(ViewOf(node.left)) == Size(node.left)
      requires ViewSize(ViewOf(node.right)) == Size(node.right)
      modifies node
      ensures node.count <= node.ids.Length
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures ViewOf(node.left) == old(ViewOf(node.left)) && ViewOf(node.right) == old(ViewOf(node.right))
      ensures node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.size == ViewSize(node.view)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
    {
      this.Pull(node);
      reveal ViewSize();
      assert node.size == ViewSize(node.view);
    }

    method RotateRight(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.left != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.left.right))
      requires node.left.priority >= node.priority
      requires node.left.right == null || node.left.right.priority <= node.priority
      requires node.right == null || node.right.priority <= node.priority
      requires node.left != node && node.left.right != node && node.right != node
      requires node.left.left != node.left
      requires node.left.right != node.left && node.right != node.left
      modifies node, node.left
      ensures root == old(node.left)
      ensures node.priority == old(node.priority)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      ensures ViewPairs(root.view) == old(ViewPairs(node.view))
    {
      var pivot: DocNode := node.left;
      assert pivot != null;
      ghost var nodeScore := node.score;
      ghost var pivotScore := pivot.score;
      assert pivotScore < nodeScore;
      assert TreeStructure(pivot, lower, Bounded(nodeScore));
      assert TreeSizes(pivot, lower, Bounded(nodeScore));
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeSizes(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeSizes(pivot.right, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), upper);
      assert TreeSizes(node.right, Bounded(nodeScore), upper);
      assert Owned(pivot.right) <= Owned(pivot);
      assert Owned(pivot) * Owned(node.right) == {};
      assert pivot in pivot.localOwned;
      assert pivot.ids in pivot.localOwned;
      assert pivot.localOwned * Owned(pivot.right) == {};
      DisjointSetExcludes(pivot.localOwned, Owned(pivot.right), pivot);
      DisjointSetExcludes(pivot.localOwned, Owned(pivot.right), pivot.ids);
      var middle := pivot.right;
      var oldRight := node.right;
      var oldLeft := pivot.left;
      assert TreeSizes(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeSizes(oldRight, Bounded(nodeScore), upper);
      assert TreeSizes(oldLeft, lower, Bounded(pivotScore));
      assert pivot in Owned(pivot);
      assert node.localOwned * Owned(pivot) == {};
      assert Owned(pivot) * node.localOwned == {};
      DisjointSetExcludes(Owned(pivot), node.localOwned, pivot);
      DisjointSetExcludes(Owned(pivot), node.localOwned, pivot.ids);
      assert Owned(pivot) * Owned(oldRight) == {};
      DisjointSetExcludes(Owned(pivot), Owned(oldRight), pivot);
      DisjointSetExcludes(Owned(pivot), Owned(oldRight), pivot.ids);
      assert node !in Owned(oldRight) && pivot !in Owned(oldRight);
      node.left := middle;
      pivot.right := node;
      assert node.left == middle && node.right == oldRight && pivot.left == oldLeft;
      assert TreeStructure(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(oldRight, Bounded(nodeScore), upper);
      assert TreeStructure(oldLeft, lower, Bounded(pivotScore));
      this.Pull(node);
      node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      assert pivot !in node.localOwned && pivot.ids !in node.localOwned;
      assert pivot !in Owned(middle) && pivot.ids !in Owned(middle);
      assert pivot !in Owned(oldRight) && pivot.ids !in Owned(oldRight);
      assert pivot !in node.owned;
      assert TreeSizes(node, Bounded(pivotScore), upper);
      assert node in node.owned && node.ids in node.owned;
      assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
      assert node !in Owned(node.left) && node.ids !in Owned(node.left);
      assert node !in Owned(node.right) && node.ids !in Owned(node.right);
      assert Owned(node.left) * Owned(node.right) == {};
      assert node.score == nodeScore && pivot.score == pivotScore;
      assert AboveLower(nodeScore, Bounded(pivotScore)) && BelowUpper(nodeScore, upper);
      assert TreeStructure(node.left, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), upper);
      assert TreeStructure(node, Bounded(pivotScore), upper);
      this.Pull(pivot);
      pivot.owned := pivot.localOwned + Owned(pivot.left) + Owned(pivot.right);
      assert pivot in pivot.owned && pivot.ids in pivot.owned;
      assert Owned(pivot.left) <= pivot.owned && Owned(pivot.right) <= pivot.owned;
      assert pivot !in Owned(pivot.left) && pivot.ids !in Owned(pivot.left);
      assert pivot !in Owned(pivot.right) && pivot.ids !in Owned(pivot.right);
      assert Owned(pivot.left) * Owned(pivot.right) == {};
      assert pivot.score == pivotScore;
      assert AboveLower(pivotScore, lower) && BelowUpper(pivotScore, upper);
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), upper);
      root := pivot;
      assert TreeStructure(pivot, lower, upper);
      assert TreeStructure(root, lower, upper);
    }

    method RotateLeft(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.right != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.right.left))
      requires node.right.priority >= node.priority
      requires node.right.left == null || node.right.left.priority <= node.priority
      requires node.left == null || node.left.priority <= node.priority
      requires node.right != node && node.right.left != node && node.left != node
      requires node.right.right != node.right
      requires node.right.left != node.right && node.left != node.right
      modifies node, node.right
      ensures root == old(node.right)
      ensures node.priority == old(node.priority)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      ensures ViewPairs(root.view) == old(ViewPairs(node.view))
    {
      var pivot: DocNode := node.right;
      ghost var nodeScore := node.score;
      ghost var pivotScore := pivot.score;
      assert TreeStructure(pivot, Bounded(node.score), upper);
      assert TreeStructure(pivot.left, Bounded(node.score), Bounded(pivot.score));
      assert TreeStructure(pivot.right, Bounded(pivot.score), upper);
      assert TreeStructure(node.left, lower, Bounded(node.score));
      var middle := pivot.left;
      var oldLeft := node.left;
      var oldRight := pivot.right;
      assert pivot in pivot.localOwned && pivot.ids in pivot.localOwned;
      assert node.localOwned * Owned(pivot) == {};
      assert pivot.localOwned * Owned(middle) == {};
      assert pivot in Owned(pivot);
      assert Owned(pivot) * Owned(oldLeft) == {};
      DisjointSetExcludes(Owned(pivot), Owned(oldLeft), pivot);
      assert node !in Owned(oldLeft) && pivot !in Owned(oldLeft);
      node.right := middle;
      pivot.left := node;
      assert node.right == middle && node.left == oldLeft && pivot.right == oldRight;
      assert TreeStructure(middle, Bounded(node.score), Bounded(pivot.score));
      assert TreeStructure(oldLeft, lower, Bounded(node.score));
      assert TreeStructure(oldRight, Bounded(pivot.score), upper);
      this.Pull(node);
      node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      assert node.owned == node.localOwned + Owned(oldLeft) + Owned(middle);
      assert pivot.localOwned * node.localOwned == {};
      assert pivot.localOwned * Owned(oldLeft) == {};
      assert pivot.localOwned * Owned(middle) == {};
      assert pivot.localOwned * node.owned == {};
      DisjointSetExcludes(pivot.localOwned, node.owned, pivot);
      DisjointSetExcludes(pivot.localOwned, node.owned, pivot.ids);
      assert node in node.owned && node.ids in node.owned;
      assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
      assert node !in Owned(node.left) && node.ids !in Owned(node.left);
      assert node !in Owned(node.right) && node.ids !in Owned(node.right);
      assert node.localOwned * Owned(node.left) == {};
      assert node.localOwned * Owned(node.right) == {};
      assert Owned(node.left) * Owned(node.right) == {};
      assert node.score == nodeScore && pivot.score == pivotScore;
      assert AboveLower(nodeScore, lower) && BelowUpper(nodeScore, Bounded(pivotScore));
      assert TreeStructure(node.left, lower, Bounded(nodeScore));
      assert TreeStructure(node.right, Bounded(nodeScore), Bounded(pivotScore));
      assert TreeStructure(node, lower, Bounded(pivot.score));
      this.Pull(pivot);
      pivot.owned := pivot.localOwned + Owned(pivot.left) + Owned(pivot.right);
      assert pivot in pivot.owned && pivot.ids in pivot.owned;
      assert Owned(pivot.left) <= pivot.owned && Owned(pivot.right) <= pivot.owned;
      assert pivot !in Owned(pivot.left) && pivot.ids !in Owned(pivot.left);
      assert pivot !in Owned(pivot.right) && pivot.ids !in Owned(pivot.right);
      assert pivot.localOwned * Owned(pivot.left) == {};
      assert pivot.localOwned * Owned(pivot.right) == {};
      assert Owned(pivot.left) * Owned(pivot.right) == {};
      assert pivot.score == pivotScore;
      assert AboveLower(pivotScore, lower) && BelowUpper(pivotScore, upper);
      assert TreeStructure(pivot.left, lower, Bounded(pivotScore));
      assert TreeStructure(pivot.right, Bounded(pivotScore), upper);
      root := pivot;
      assert TreeStructure(root, lower, upper);
      assert TreeSizes(root, lower, upper);
    }

    method {:isolate_assertions} InsertAt(node: DocNode?, score: int, id: int, priority: int, lower: ScoreLimit, upper: ScoreLimit) returns (result: DocNode)
      requires TreeShape(node, lower, upper)
      requires TreeHeap(node, lower, upper)
      requires AboveLower(score, lower) && BelowUpper(score, upper)
      modifies TreeFootprint(node, lower, upper)
      ensures TreeShape(result, lower, upper)
      ensures TreeHeap(result, lower, upper)
      ensures (forall obj :: obj in result.created ==> fresh(obj))
      ensures result.owned == old(TreeFootprint(node, lower, upper)) + result.created
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)}
      ensures node == null ==> result.left == null && result.right == null
      ensures node != null && result.priority > old(node.priority) ==>
        (result.left == null || result.left.priority <= old(node.priority)) &&
        (result.right == null || result.right.priority <= old(node.priority))
      decreases Size(node)
    {
      ghost var initialFootprint := TreeFootprint(node, lower, upper);
      if node == null {
        result := new DocNode(score, id, priority);
        result.created := {result, result.ids};
        assert result.score == score;
        assert AboveLower(result.score, lower) && BelowUpper(result.score, upper);
        assert result.left == null && result.right == null;
        reveal LocalOwnership();
        reveal ViewShape();
        reveal ViewIdsSorted();
        reveal ViewSize();
        assert LocalOwnership(result);
        match result.view
          case EmptyView => assert false;
          case ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView) =>
            assert viewScore == result.score;
            assert viewIds == [id];
            assert viewSize == 1;
            assert leftView == EmptyView && rightView == EmptyView;
            assert ViewIdsSorted(viewIds);
            assert viewSize == |viewIds| + ViewSize(leftView) + ViewSize(rightView);
            assert AboveLower(viewScore, lower);
            assert BelowUpper(viewScore, upper);
            assert ViewShape(EmptyView, lower, Bounded(viewScore));
            assert ViewShape(EmptyView, Bounded(viewScore), upper);
            assert ViewShape(ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView), lower, upper);
            reveal ViewHeap();
            assert ViewHeap(result.view);
        assert ViewShape(result.view, lower, upper);
        assert result.count == 1;
        assert result.size == 1;
        assert Size(result.left) == 0 && Size(result.right) == 0;
        reveal TreeStructure();
        reveal TreeSizes();
        assert TreeStructure(result, lower, upper);
        assert result.size == result.count + Size(result.left) + Size(result.right);
        assert TreeSizes(result.left, lower, Bounded(result.score));
        assert TreeSizes(result.right, Bounded(result.score), upper);
        assert result.left == null && result.right == null;
        assert TreeSizes(result, lower, upper);
        assert TreeShape(result, lower, upper);
        assert TreeShape(result.left, lower, Bounded(result.score));
        assert TreeShape(result.right, Bounded(result.score), upper);
        assert result.owned == result.created;
      } else {
        result := node;
        if score == node.score {
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          var oldRightNode := node.right;
          TreeShapeChildren(node, lower, upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          node.InsertId(id);
          result.created := node.created;
          assert node.localOwned == oldLocalOwned + result.created;
          assert oldLeftOwned * oldRightOwned == {};
          assert node.owned == node.localOwned + Owned(node.left) + Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.score == old(node.score);
          assert node.priority == old(node.priority);
          assert node in node.localOwned && node.ids in node.localOwned;
          assert node.localOwned <= node.owned;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          assert TreeStructure(oldLeftNode, lower, Bounded(node.score));
          assert TreeStructure(oldRightNode, Bounded(node.score), upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.right != node;
          assert node.left == oldLeftNode && node.right == oldRightNode;
          if oldLeftNode != null { assert ViewHeap(oldLeftNode.view); }
          if oldRightNode != null { assert ViewHeap(oldRightNode.view); }
          reveal ViewHeap();
          assert ViewHeap(node.view);
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == oldNodeOwned + result.created;
        } else if score < node.score {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert node.ids !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert TreeShape(node.right, Bounded(node.score), upper);
          var oldRightNode := node.right;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftFootprint := TreeFootprint(node.left, lower, Bounded(node.score));
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          assert oldLeftFootprint == oldLeftOwned;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldLeftOwned && node.ids !in oldLeftOwned;
          if oldRightNode != null {
            assert oldRightNode in oldRightOwned;
            assert oldLeftFootprint == oldLeftOwned;
            assert oldRightOwned * oldLeftFootprint == {};
            DisjointSetExcludes(oldRightOwned, oldLeftFootprint, oldRightNode);
          }
          if oldRightNode != null {
            assert oldRightNode in oldRightOwned;
            assert oldRightNode !in oldLeftFootprint;
          }
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedLeft := this.InsertAt(oldLeftNode, score, id, priority, lower, Bounded(node.score));
          ghost var childCreated := insertedLeft.created;
            assert insertedLeft.owned == oldLeftOwned + childCreated;
          assert node.localOwned == oldLocalOwned;
          assert oldLocalOwned * oldLeftOwned == {};
          assert childCreated * oldLocalOwned == {};
          assert forall obj :: obj in oldRightOwned ==> !fresh(obj);
          assert childCreated * oldRightOwned == {};
          assert insertedLeft.owned * oldRightOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.right == old(node.right);
          assert node.owned == old(node.owned);
          assert node.owned == oldNodeOwned;
          assert TreeShape(insertedLeft, lower, Bounded(node.score));
          reveal ViewHeap();
          assert ViewHeap(insertedLeft.view);
          assert node.right == oldRightNode;
          assert Owned(oldRightNode) == oldRightOwned;
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          if oldRightNode != null { reveal ViewHeap(); assert ViewHeap(oldRightNode.view); }
          node.left := insertedLeft;
          node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
          assert Owned(node.left) == insertedLeft.owned;
          assert Owned(node.right) == oldRightOwned;
          assert node.owned == oldLocalOwned + oldLeftOwned + (oldRightOwned + childCreated);
          assert node.owned == oldNodeOwned + childCreated;
          assert node.owned == oldNodeOwned + childCreated;
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.SortedIds() && node.count > 0;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.left.right != node;
          assert node.right != node;
          assert node.left.left != node.left;
          assert node.left.right != node.left;
          assert node.right != node.left;
          reveal ViewHeap();
          if node.left != null { assert ViewHeap(node.left.view); }
          if node.right != null { assert ViewHeap(node.right.view); }
          if node.left.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(node.left.view);
            if node.left.right != null { assert ViewHeap(node.left.right.view); }
            assert node.right == null || ViewHeap(node.right.view);
            result := this.RotateRight(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          assert result.priority > old(node.priority) ==>
            (result.left == null || result.left.priority <= old(node.priority)) &&
            (result.right == null || result.right.priority <= old(node.priority));
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        } else {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert node.ids !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert TreeShape(node.left, lower, Bounded(node.score));
          var oldLeftNode := node.left;
          ghost var oldNodeOwned := node.owned;
          ghost var oldRightFootprint := TreeFootprint(node.right, Bounded(node.score), upper);
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldRightNode := node.right;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldRightOwned && node.ids !in oldRightOwned;
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedRight := this.InsertAt(oldRightNode, score, id, priority, Bounded(node.score), upper);
          ghost var childCreated := insertedRight.created;
            assert insertedRight.owned == oldRightFootprint + childCreated;
          assert node.localOwned == oldLocalOwned;
          assert oldLocalOwned * oldRightOwned == {};
          assert childCreated * oldLocalOwned == {};
          assert forall obj :: obj in oldLeftOwned ==> !fresh(obj);
          assert childCreated * oldLeftOwned == {};
          assert insertedRight.owned * oldLeftOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.left == old(node.left);
          assert node.owned == old(node.owned);
          assert node.owned == oldNodeOwned;
          assert TreeShape(insertedRight, Bounded(node.score), upper);
          reveal ViewHeap();
          assert ViewHeap(insertedRight.view);
          assert node.left == oldLeftNode;
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          node.right := insertedRight;
          node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
          assert Owned(node.left) == oldLeftOwned;
          assert Owned(node.right) == insertedRight.owned;
          assert node.owned == oldLocalOwned + oldLeftOwned + (oldRightOwned + childCreated);
          assert node.owned == oldNodeOwned + childCreated;
          assert node.owned == oldNodeOwned + childCreated;
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
          assert node.localOwned * Owned(node.left) == {};
          assert node.localOwned * Owned(node.right) == {};
          assert Owned(node.left) * Owned(node.right) == {};
          assert node.SortedIds() && node.count > 0;
          assert AboveLower(node.score, lower) && BelowUpper(node.score, upper);
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.right != node;
          assert node.right.left != node;
          assert node.left != node;
          assert node.right.right != node.right;
          assert node.right.left != node.right;
          assert node.left != node.right;
          reveal ViewHeap();
          if node.left != null { assert ViewHeap(node.left.view); }
          if node.right != null { assert ViewHeap(node.right.view); }
          if node.right.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(ViewOf(node.left));
            assert ViewHeap(ViewOf(node.right));
            assert ViewHeap(ViewOf(node.right.left));
            result := this.RotateLeft(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          assert result.priority > old(node.priority) ==>
            (result.left == null || result.left.priority <= old(node.priority)) &&
            (result.right == null || result.right.priority <= old(node.priority));
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        }
      }
    }

    method {:isolate_assertions} Add(score: int, id: int)
      requires this.Valid()
      modifies this, this.Footprint()
      ensures this.Valid()
      ensures ViewPairs(ViewOf(this.root)) == old(ViewPairs(ViewOf(this.root))) + {(score, id)}
      ensures forall obj :: obj in this.Footprint() - old(this.Footprint()) ==> fresh(obj)
      ensures fresh(this.Footprint() - old(this.Footprint()))
    {
      GlobalToTree(this.root, Unbounded, Unbounded);
      var priority := ((score + 1) * 1103515245 + (id + 1) * 12345) % 2147483647;
      this.root := this.InsertAt(this.root, score, id, priority, Unbounded, Unbounded);
      TreeToGlobal(this.root, Unbounded, Unbounded);
    }

    method {:isolate_assertions} Merge(left: DocNode?, right: DocNode?, ghost split: int) returns (result: DocNode?)
      requires GlobalInvariant(left) && GlobalInvariant(right)
      requires ViewAllLess(ViewOf(left), split) && ViewAllGreater(ViewOf(right), split)
      requires GlobalFootprint(left) * GlobalFootprint(right) == {}
      modifies GlobalFootprint(left) + GlobalFootprint(right)
      decreases Size(left) + Size(right)
      ensures left != null || right != null ==> result != null
      ensures ViewOf(result) == ViewJoin(old(ViewOf(left)), old(ViewOf(right)))
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(left))) + old(ViewPairs(ViewOf(right)))
      ensures result == null || result.size == ViewSize(result.view)
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures GlobalInvariant(result)
      ensures GlobalFootprint(result) == old(GlobalFootprint(left) + GlobalFootprint(right))
      ensures old(GlobalSorted(left) && GlobalSorted(right)) ==> GlobalSorted(result)
      ensures forall bound: int ::
        old(ViewAllLess(ViewOf(left), bound) && ViewAllLess(ViewOf(right), bound)) ==>
        ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int ::
        old(ViewAllGreater(ViewOf(left), bound) && ViewAllGreater(ViewOf(right), bound)) ==>
        ViewAllGreater(ViewOf(result), bound)
    {
      ghost var oldLeftView := ViewOf(left);
      ghost var oldRightView := ViewOf(right);
      ViewJoinPreservesPairs(oldLeftView, oldRightView);
      ghost var initialFootprint := GlobalFootprint(left) + GlobalFootprint(right);
      ghost var inputsSorted := GlobalSorted(left) && GlobalSorted(right);
      assert ViewBST(oldLeftView) && ViewBST(oldRightView);
      assert ViewHeap(oldLeftView) && ViewHeap(oldRightView);
      ViewJoinPreservesBST(oldLeftView, oldRightView, split);
      ViewJoinPreservesHeap(oldLeftView, oldRightView);
      forall bound: int | ViewAllLess(oldLeftView, bound) && ViewAllLess(oldRightView, bound)
        ensures ViewAllLess(ViewJoin(oldLeftView, oldRightView), bound)
      {
        ViewJoinPreservesAllLess(oldLeftView, oldRightView, bound);
      }
      forall bound: int | ViewAllGreater(oldLeftView, bound) && ViewAllGreater(oldRightView, bound)
        ensures ViewAllGreater(ViewJoin(oldLeftView, oldRightView), bound)
      {
        ViewJoinPreservesAllGreater(oldLeftView, oldRightView, bound);
      }
      if left == null {
        result := right;
        reveal ViewJoin();
        assert result == null || result.view == ViewJoin(oldLeftView, oldRightView);
        GlobalSizeView(result);
         assert result == null || result.size == ViewSize(result.view);
        
      }
      else if right == null {
        result := left;
        reveal ViewJoin();
        assert result == null || result.view == ViewJoin(oldLeftView, oldRightView);
        GlobalSizeView(result);
         assert result == null || result.size == ViewSize(result.view);
        
      }
      else if left.priority > right.priority {
        GlobalChildren(left);
        GlobalChildrenDisjoint(left);
        if inputsSorted { GlobalSortedChildren(left); }
        assert left.count <= left.ids.Length;
        
        assert left in GlobalFootprint(left);
        assert left !in GlobalFootprint(left.right);
        DisjointSetExcludes(GlobalFootprint(left), GlobalFootprint(right), left);
        ViewAllLessChildren(ViewOf(left), split);
        ViewAllGreaterChildren(ViewOf(right), split);
        assert ViewAllLess(ViewOf(left.right), split);
        reveal GlobalSizes();
        
        assert GlobalFootprint(left.right) * GlobalFootprint(right) == {};
        ghost var oldMiddleView := ViewOf(left.right);
        ghost var oldFarChild := left.left;
        ghost var oldFarView := ViewOf(left.left);
        ghost var oldFarSize := Size(left.left);
        ghost var oldFarFootprint := GlobalFootprint(oldFarChild);
        assert GlobalFootprint(left.left) * (GlobalFootprint(left.right) + GlobalFootprint(right)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left.right) + GlobalFootprint(right), oldFarChild.ids);
        }
        GlobalSizeView(left.left);
        label BeforeLeftMerge:
        left.right := this.Merge(left.right, right, split);
        assert unchanged@BeforeLeftMerge(oldFarFootprint);
        assert left.right != null;
        assert left.right.view == ViewJoin(oldMiddleView, oldRightView);
        assert left.left == oldFarChild;
        assert ViewOf(left.left) == oldFarView;
        assert Size(left.left) == oldFarSize;
        assert GlobalInvariant(left.left) && GlobalInvariant(left.right);
        
        
        left.owned := left.localOwned + Owned(left.left) + Owned(left.right);
        assert left.count <= left.ids.Length;
        this.Pull(left);
        
        
        
        assert left.view == ViewNode(left.score, left.priority, left.ids[..left.count], left.size, ViewOf(left.left), ViewOf(left.right));
         
        if oldMiddleView != EmptyView {
          assert oldLeftView != EmptyView;
          assert oldRightView != EmptyView;
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert parentRight == oldMiddleView;
            reveal ViewOf();
            assert oldMiddleView != EmptyView;
            match oldRightView
            case ViewNode(_, rightPriority, _, _, _, _) => assert parentPriority > rightPriority;
            ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);
            
            
        } else {
          assert oldRightView != EmptyView;
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldRightView
            case ViewNode(_, rightPriority, _, _, _, _) => assert parentPriority > rightPriority;
            ViewJoinRewireLeftEmpty(parentScore, parentPriority, parentIds, parentLeft, oldRightView);
            
            
        }
        
        
        
        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireLeft(parentScore, parentPriority, parentIds, parentLeft, oldMiddleView, oldRightView);
        } else {
          match oldLeftView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireLeftEmpty(parentScore, parentPriority, parentIds, parentLeft, oldRightView);
            
        }
        assert left.view == ViewNode(left.score, left.priority, left.ids[..left.count], left.size, ViewOf(left.left), ViewOf(left.right));
         
        assert ViewOf(left) == ViewJoin(oldLeftView, oldRightView);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal LocalOwnership();
        assert GlobalInvariant(left);
        assert GlobalFootprint(left) == initialFootprint;
        assert inputsSorted ==> GlobalSorted(left);
        result := left;
      } else {
        GlobalChildren(right);
        GlobalChildrenDisjoint(right);
        if inputsSorted { GlobalSortedChildren(right); }
        assert right.count <= right.ids.Length;
        
        assert right in GlobalFootprint(right);
        DisjointSetExcludes(GlobalFootprint(right), GlobalFootprint(left), right);
        assert left != null;
        ViewAllLessChildren(ViewOf(left), split);
        ViewAllGreaterChildren(ViewOf(right), split);
        assert ViewAllGreater(ViewOf(right.left), split);
        reveal GlobalSizes();

        assert right !in Owned(left) && right !in Owned(right.left);
        assert GlobalFootprint(left) * GlobalFootprint(right.left) == {};
        ghost var oldMiddleView := ViewOf(right.left);
        ghost var oldFarChild := right.right;
        ghost var oldFarView := ViewOf(right.right);
        ghost var oldFarSize := Size(right.right);
        ghost var oldFarFootprint := GlobalFootprint(oldFarChild);
        assert GlobalFootprint(right.right) * (GlobalFootprint(left) + GlobalFootprint(right.left)) == {};
        assert GlobalInvariant(oldFarChild);
        if oldFarChild != null {
          assert oldFarChild in GlobalFootprint(oldFarChild);
          assert oldFarChild.ids in GlobalFootprint(oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild);
          DisjointSetExcludes(GlobalFootprint(oldFarChild), GlobalFootprint(left) + GlobalFootprint(right.left), oldFarChild.ids);
        }
        
        GlobalSizeView(right.right);
        label BeforeRightMerge:
        right.left := this.Merge(left, right.left, split);
        assert unchanged@BeforeRightMerge(oldFarFootprint);
        assert right.left != null;
        assert right.left.view == ViewJoin(oldLeftView, oldMiddleView);
        assert right.right == oldFarChild;
        assert ViewOf(right.right) == oldFarView;
        assert Size(right.right) == oldFarSize;
        assert GlobalInvariant(right.left) && GlobalInvariant(right.right);
        
        
        
        
        right.owned := right.localOwned + Owned(right.left) + Owned(right.right);
        assert right.count <= right.ids.Length;
        this.Pull(right);
        
        
        
        assert right.view == ViewNode(right.score, right.priority, right.ids[..right.count], right.size, ViewOf(right.left), ViewOf(right.right));
        
        
        
        if oldMiddleView != EmptyView {
          assert oldLeftView != EmptyView;
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            reveal ViewOf();
            assert parentLeft == oldMiddleView;
            
            assert oldMiddleView != EmptyView;
            match oldLeftView
            case ViewNode(_, leftPriority, _, _, _, _) => assert leftPriority <= parentPriority;
            
        } else {
          assert oldLeftView != EmptyView;
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            assert oldMiddleView == EmptyView;
            match oldLeftView
            case ViewNode(_, leftPriority, _, _, _, _) => assert leftPriority <= parentPriority;
            
        }
        
        
        
        reveal ViewJoin();
        if oldMiddleView != EmptyView {
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireRight(parentScore, parentPriority, parentIds, oldLeftView, oldMiddleView, parentRight);
        } else {
          match oldRightView
          case ViewNode(parentScore, parentPriority, parentIds, _, parentLeft, parentRight) =>
            ViewJoinRewireRightEmpty(parentScore, parentPriority, parentIds, oldLeftView, parentRight);
        }
        
        
        
        assert ViewOf(right) == ViewJoin(oldLeftView, oldRightView);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal LocalOwnership();
        assert GlobalInvariant(right);
        assert GlobalFootprint(right) == initialFootprint;
        assert inputsSorted ==> GlobalSorted(right);
        result := right;
      }
    }

    method {:isolate_assertions} RemoveAt(node: DocNode?, score: int, id: int) returns (result: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      modifies GlobalFootprint(node)
      decreases Size(node)
      ensures GlobalInvariant(result) && GlobalSorted(result)
      ensures GlobalFootprint(result) <= old(GlobalFootprint(node))
      ensures ViewBST(ViewOf(result)) && ViewHeap(ViewOf(result))
      ensures result == null || result.size == ViewSize(result.view)
      ensures node != null ==> ViewRootAtMost(ViewOf(result), old(node.priority))
      ensures forall bound: int :: old(ViewAllLess(ViewOf(node), bound)) ==> ViewAllLess(ViewOf(result), bound)
      ensures forall bound: int :: old(ViewAllGreater(ViewOf(node), bound)) ==> ViewAllGreater(ViewOf(result), bound)
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) - {(score, id)}
    {
      if node == null { result := null; return; }
      ghost var initialView := ViewOf(node);
      ghost var initialFootprint := GlobalFootprint(node);
      ghost var initialLocalOwned := node.localOwned;
      ghost var initialLeftOwned := Owned(node.left);
      ghost var initialRightOwned := Owned(node.right);
      GlobalChildren(node);
      GlobalSortedChildren(node);
      GlobalChildrenDisjoint(node);
      ViewBSTNodeChildren(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
      ghost var originalLeft := ViewOf(node.left);
      ghost var originalRight := ViewOf(node.right);
      ghost var originalIds := node.ids[..node.count];
      if score <= node.score { ViewGreaterExcludes(originalRight, node.score, score, id); }
      if score >= node.score { ViewLessExcludes(originalLeft, node.score, score, id); }
      if score < node.score {
        ghost var oldChildView := ViewOf(node.left);
        ghost var farChild := node.right;
        ghost var farFootprint := GlobalFootprint(farChild);
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert node !in GlobalFootprint(node.left);
        assert GlobalFootprint(farChild) * GlobalFootprint(node.left) == {};
        if farChild != null {
          assert farChild in GlobalFootprint(farChild) && farChild.ids in GlobalFootprint(farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.left), farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.left), farChild.ids);
        }
        assert ViewAllLess(oldChildView, node.score);
        label BeforeLeftRemoval:
        node.left := this.RemoveAt(node.left, score, id);
        assert unchanged@BeforeLeftRemoval(farFootprint);
        assert node.right == farChild;
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert ViewAllLess(ViewOf(node.left), node.score);
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
        forall bound: int | ViewAllLess(initialView, bound)
          ensures ViewAllLess(ViewOf(node.left), bound)
        {
          ViewAllLessChildren(initialView, bound);
          assert ViewAllLess(oldChildView, bound);
        }
        node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      } else if score > node.score {
        ghost var oldChildView := ViewOf(node.right);
        ghost var farChild := node.left;
        ghost var farFootprint := GlobalFootprint(farChild);
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert node !in GlobalFootprint(node.right);
        assert GlobalFootprint(farChild) * GlobalFootprint(node.right) == {};
        if farChild != null {
          assert farChild in GlobalFootprint(farChild) && farChild.ids in GlobalFootprint(farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.right), farChild);
          DisjointSetExcludes(GlobalFootprint(farChild), GlobalFootprint(node.right), farChild.ids);
        }
        assert ViewAllGreater(oldChildView, node.score);
        label BeforeRightRemoval:
        node.right := this.RemoveAt(node.right, score, id);
        assert unchanged@BeforeRightRemoval(farFootprint);
        assert node.left == farChild;
        assert GlobalInvariant(farChild) && GlobalSorted(farChild);
        assert ViewAllGreater(ViewOf(node.right), node.score);
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
        forall bound: int | ViewAllLess(initialView, bound)
          ensures ViewAllLess(ViewOf(node.right), bound)
        {
          ViewAllLessChildren(initialView, bound);
          assert ViewAllLess(oldChildView, bound);
        }
        node.owned := node.localOwned + Owned(node.left) + Owned(node.right);
      } else {
        node.RemoveId(id);
        if node.count == 0 {
          result := this.Merge(node.left, node.right, node.score);
          return;
        }
        assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
        assert GlobalSorted(node.left) && GlobalSorted(node.right);
      }
      assert node.localOwned == initialLocalOwned;
      assert Owned(node.left) <= initialLeftOwned;
      assert Owned(node.right) <= initialRightOwned;
      assert node !in Owned(node.left) && node !in Owned(node.right);
      assert node.left != node && node.right != node;
      ghost var beforePullLeft := ViewOf(node.left);
      ghost var beforePullRight := ViewOf(node.right);
      assert GlobalInvariant(node.left) && GlobalInvariant(node.right);
      GlobalSizeView(node.left);
      GlobalSizeView(node.right);
      assert ViewAllLess(ViewOf(node.left), node.score);
      assert ViewAllGreater(ViewOf(node.right), node.score);
      assert node.SortedIds();
      assert GlobalSorted(node.left) && GlobalSorted(node.right);
      this.Pull(node);
      assert ViewOf(node.left) == beforePullLeft && ViewOf(node.right) == beforePullRight;
      assert node.owned <= initialFootprint;
      assert LocalOwnership(node);
      assert GlobalStructure(node.left) && GlobalStructure(node.right);
      assert ViewBST(ViewOf(node.left)) && ViewBST(ViewOf(node.right));
      assert ViewAllLess(ViewOf(node.left), node.score);
      assert ViewAllGreater(ViewOf(node.right), node.score);
      assert ViewBST(node.view);
      forall bound: int | ViewAllLess(initialView, bound)
        ensures ViewAllLess(ViewOf(node), bound)
      {
        ViewAllLessChildren(initialView, bound);
        reveal ViewAllLess();
        assert ViewAllLess(ViewOf(node.left), bound);
        assert ViewAllLess(ViewOf(node.right), bound);
      }
      assert GlobalStructure(node);
      assert GlobalSizes(node);
      assert GlobalHeap(node);
      assert GlobalSorted(node);
      result := node;
    }

    method {:isolate_assertions} Remove(score: int, id: int)
      requires this.Valid()
      modifies this, this.Footprint()
      ensures this.Valid()
      ensures ViewPairs(ViewOf(this.root)) == old(ViewPairs(ViewOf(this.root))) - {(score, id)}
      ensures this.Footprint() <= old(this.Footprint())
    {
      this.root := this.RemoveAt(this.root, score, id);
    }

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