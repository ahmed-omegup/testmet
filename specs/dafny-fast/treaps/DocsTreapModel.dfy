module FastDocsTreapModel {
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

  ghost predicate ViewBST(view: TreeView)
    decreases view
  {
    match view
    case EmptyView => true
    case ViewNode(score, _, _, _, left, right) =>
      ViewBST(left) && ViewBST(right) &&
      ViewAllLess(left, score) && ViewAllGreater(right, score)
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

}
