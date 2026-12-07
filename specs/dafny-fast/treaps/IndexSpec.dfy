module FastIndexSpec {
  ghost function RangeIds(entries: seq<(int, int)>, minScore: int, maxScore: int): seq<int>
    decreases |entries|
  {
    if |entries| == 0 then []
    else if minScore <= entries[0].0 <= maxScore then
      [entries[0].1] + RangeIds(entries[1..], minScore, maxScore)
    else
      RangeIds(entries[1..], minScore, maxScore)
  }

  ghost function TakeIds(ids: seq<int>, limit: nat): seq<int>
    decreases |ids|
  {
    if limit == 0 || |ids| == 0 then []
    else [ids[0]] + TakeIds(ids[1..], limit - 1)
  }

  lemma TakeIdsComeFromSequence(ids: seq<int>, limit: nat)
    ensures forall id: int :: id in TakeIds(ids, limit) ==> id in ids
    decreases |ids|
  {
    if limit > 0 && |ids| > 0 {
      TakeIdsComeFromSequence(ids[1..], limit - 1);
      assert TakeIds(ids, limit) == [ids[0]] + TakeIds(ids[1..], limit - 1);
      forall id: int | id in TakeIds(ids, limit)
        ensures id in ids
      {
        if id == ids[0] {
          assert id in ids;
        } else {
          assert id in TakeIds(ids[1..], limit - 1);
          assert id in ids[1..];
          assert id in ids;
        }
      }
    }
  }

  lemma RangeIdsComeFromEntries(entries: seq<(int, int)>, minScore: int, maxScore: int)
    ensures forall id: int :: id in RangeIds(entries, minScore, maxScore) ==>
      exists pair: (int, int) :: pair in entries && pair.1 == id &&
        minScore <= pair.0 <= maxScore
    decreases |entries|
  {
    if |entries| > 0 {
      RangeIdsComeFromEntries(entries[1..], minScore, maxScore);
      if minScore <= entries[0].0 <= maxScore {
        assert RangeIds(entries, minScore, maxScore) ==
          [entries[0].1] + RangeIds(entries[1..], minScore, maxScore);
        forall id: int | id in RangeIds(entries, minScore, maxScore)
          ensures exists pair: (int, int) :: pair in entries && pair.1 == id &&
            minScore <= pair.0 <= maxScore
        {
          if id == entries[0].1 {
            assert entries[0] in entries;
          } else {
            assert id in RangeIds(entries[1..], minScore, maxScore);
            var pair: (int, int) :| pair in entries[1..] && pair.1 == id &&
              minScore <= pair.0 <= maxScore;
            assert pair in entries;
          }
        }
      } else {
        assert RangeIds(entries, minScore, maxScore) == RangeIds(entries[1..], minScore, maxScore);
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

  ghost predicate EntryLess(left: (int, int), right: (int, int))
  {
    left.0 < right.0 || (left.0 == right.0 && left.1 < right.1)
  }

  ghost predicate EntriesSorted(entries: seq<(int, int)>)
  {
    forall left, right :: 0 <= left < right < |entries| ==>
      EntryLess(entries[left], entries[right])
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

  lemma EntriesBeforeRankAsSet(entries: seq<(int, int)>, score: int, hasId: bool, id: int)
    requires EntriesSorted(entries)
    ensures EntriesBeforeRank(entries, score, hasId, id) ==
      |set pair: (int, int) | pair in entries && EntryBeforeRank(pair, score, hasId, id)|
    decreases |entries|
  {
    if |entries| > 0 {
      assert EntriesSorted(entries[1..]);
      EntriesBeforeRankAsSet(entries[1..], score, hasId, id);
      assert entries[0] !in entries[1..] by {
        if entries[0] in entries[1..] {
          var i: nat :| i < |entries[1..]| && entries[1..][i] == entries[0];
          assert EntryLess(entries[0], entries[i + 1]);
        }
      }
      ghost var rest := set pair: (int, int) |
        pair in entries[1..] && EntryBeforeRank(pair, score, hasId, id);
      ghost var all := set pair: (int, int) |
        pair in entries && EntryBeforeRank(pair, score, hasId, id);
      assert all == rest + (if EntryBeforeRank(entries[0], score, hasId, id) then {entries[0]} else {});
      assert entries[0] !in rest;
    }
  }

  lemma EntriesBeforeRankAfterRemove(before: seq<(int, int)>, after: seq<(int, int)>,
      removed: (int, int), score: int, hasId: bool, id: int)
    requires EntriesSorted(before) && EntriesSorted(after)
    requires removed in before
    requires (set pair: (int, int) | pair in after) ==
      (set pair: (int, int) | pair in before) - {removed}
    ensures EntriesBeforeRank(after, score, hasId, id) ==
      EntriesBeforeRank(before, score, hasId, id) -
        (if EntryBeforeRank(removed, score, hasId, id) then 1 else 0)
  {
    EntriesBeforeRankAsSet(before, score, hasId, id);
    EntriesBeforeRankAsSet(after, score, hasId, id);
    ghost var oldBefore := set pair: (int, int) |
      pair in before && EntryBeforeRank(pair, score, hasId, id);
    ghost var newBefore := set pair: (int, int) |
      pair in after && EntryBeforeRank(pair, score, hasId, id);
    ghost var beforePairs := set pair: (int, int) | pair in before;
    ghost var afterPairs := set pair: (int, int) | pair in after;
    forall pair: (int, int)
      ensures pair in newBefore <==> pair in oldBefore - {removed}
    {
      assert (pair in after) <==> (pair in afterPairs);
      assert (pair in before) <==> (pair in beforePairs);
      assert (pair in after) <==> (pair in before && pair != removed);
    }
    assert newBefore == oldBefore - {removed};
    if EntryBeforeRank(removed, score, hasId, id) {
      assert removed in oldBefore;
      assert oldBefore == newBefore + {removed};
    } else {
      assert removed !in oldBefore;
      assert newBefore == oldBefore;
    }
  }

  lemma RangeIdsCount(entries: seq<(int, int)>, minScore: int, maxScore: int)
    ensures |RangeIds(entries, minScore, maxScore)| ==
      (if EntriesAtMost(entries, maxScore) > EntriesBeforeRank(entries, minScore, false, 0)
       then EntriesAtMost(entries, maxScore) - EntriesBeforeRank(entries, minScore, false, 0)
       else 0)
    ensures minScore <= maxScore ==>
      EntriesBeforeRank(entries, minScore, false, 0) <= EntriesAtMost(entries, maxScore)
    ensures minScore > maxScore ==>
      EntriesAtMost(entries, maxScore) <= EntriesBeforeRank(entries, minScore, false, 0)
    decreases |entries|
  {
    if |entries| > 0 {
      RangeIdsCount(entries[1..], minScore, maxScore);
    }
  }
}
