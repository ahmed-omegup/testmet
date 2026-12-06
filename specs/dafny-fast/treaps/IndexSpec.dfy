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
