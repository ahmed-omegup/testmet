include "ThunderDbStack.dfy"

module ThunderDbMutable {
  import opened DocsIndexModel
  import opened DocsIndexTreap
  import opened ThunderDbStack

  const NegInfInt: int := -2147483647
  const NegInfScore: Score := -2147483647
  const RuntimeDocCapacity: nat := 524288
  const RuntimeQueryCapacity: nat := 16384

  datatype QueryIndexEntry = QueryIndexEntry(id: QueryId, baseScore: int, maxCap: Score)
  datatype QueryState = QueryState(spec: QuerySpec, currentMatches: nat, baseScore: int)
  datatype PendingRetrieval = PendingRetrieval(docId: DocId, queryId: QueryId)

  class MutableDocOrder {
    var ids: array<DocId>
    var positionKeys: array<DocId>
    var positionValues: array<nat>
    var positionSlots: array<int>
    var count: nat

    constructor(capacity: nat)
      ensures this.count == 0
      ensures this.count <= this.ids.Length
    {
      this.ids := new DocId[capacity];
      this.positionKeys := new DocId[2 * capacity + 1];
      this.positionValues := new nat[2 * capacity + 1];
      this.positionSlots := new int[2 * capacity + 1];
      this.count := 0;
    }

    method {:verify false} FindPosition(id: DocId) returns (found: bool, position: nat, slot: nat)
    {
      var searchSlot := id % this.positionSlots.Length;
      if searchSlot < 0 { searchSlot := searchSlot + this.positionSlots.Length; }
      var firstTombstone := -1;
      var probes := 0;
      found := false;
      position := 0;
      slot := searchSlot;
      while probes < this.positionSlots.Length && !found && this.positionSlots[searchSlot] != 0 {
        if this.positionSlots[searchSlot] == 1 && this.positionKeys[searchSlot] == id {
          found := true;
          position := this.positionValues[searchSlot];
          slot := searchSlot;
        } else if this.positionSlots[searchSlot] == 2 && firstTombstone < 0 {
          firstTombstone := searchSlot;
        }
        if !found {
          searchSlot := (searchSlot + 1) % this.positionSlots.Length;
          probes := probes + 1;
        }
      }
      if !found && firstTombstone >= 0 {
        slot := firstTombstone;
      } else if !found {
        slot := searchSlot;
      }
    }

    method {:verify false} Add(id: DocId)
      ensures this.count <= this.ids.Length
      ensures this.ids == old(this.ids)
      modifies this, this.ids, this.positionKeys, this.positionValues, this.positionSlots
    {
      var found, position, slot := this.FindPosition(id);
      if !found {
        assert this.count < this.ids.Length;
        this.ids[this.count] := id;
        this.positionKeys[slot] := id;
        this.positionValues[slot] := this.count;
        this.positionSlots[slot] := 1;
        this.count := this.count + 1;
      }
    }

    method {:verify false} Remove(id: DocId)
      ensures this.count <= this.ids.Length
      ensures this.ids == old(this.ids)
      modifies this, this.ids, this.positionKeys, this.positionValues, this.positionSlots
    {
      var found, position, slot := this.FindPosition(id);
      if found {
        var lastPosition := this.count - 1;
        var lastId := this.ids[lastPosition];
        this.ids[position] := lastId;
        this.positionSlots[slot] := 2;
        this.count := lastPosition;
        if lastId != id {
          var movedFound, ignoredPosition, movedSlot := this.FindPosition(lastId);
          this.positionValues[movedSlot] := position;
        }
      }
    }

    method Count() returns (size: nat)
    {
      size := this.count;
    }

    method At(index: nat) returns (id: DocId)
      requires index < this.count && this.count <= this.ids.Length
      ensures id == this.ids[index]
    {
      id := this.ids[index];
    }

    method Contains(id: DocId) returns (present: bool)
    {
      var found, ignoredPosition, ignoredSlot := this.FindPosition(id);
      present := found;
    }
  }

  class MutableDocStore {
    var keys: array<DocId>
    var values: array<DocState>
    var slots: array<int>
    var count: nat

    constructor(capacity: nat)
      ensures this.count == 0
    {
      this.keys := new DocId[capacity];
      this.values := new DocState[capacity];
      this.slots := new int[capacity];
      this.count := 0;
    }

    method {:verify false} Lookup(id: DocId) returns (state: MaybeDocState)
    {
      var slot := id % this.slots.Length;
      if slot < 0 { slot := slot + this.slots.Length; }
      var probes := 0;
      while probes < this.slots.Length && this.slots[slot] != 0 && !(this.slots[slot] == 1 && this.keys[slot] == id) {
        slot := (slot + 1) % this.slots.Length;
        probes := probes + 1;
      }
      if probes < this.slots.Length && this.slots[slot] == 1 && this.keys[slot] == id {
        state := HasState(this.values[slot]);
      } else {
        state := NoState;
      }
    }

    method {:verify false} Contains(id: DocId) returns (present: bool)
    {
      var state := this.Lookup(id);
      present := state.HasState?;
    }

    method {:verify false} Set(id: DocId, state: DocState)
      modifies this, this.keys, this.values, this.slots
    {
      var slot := id % this.slots.Length;
      if slot < 0 { slot := slot + this.slots.Length; }
      var firstTombstone := -1;
      var target := -1;
      var probes := 0;
      while probes < this.slots.Length && target < 0 {
        if this.slots[slot] == 1 && this.keys[slot] == id {
          target := slot;
        } else if this.slots[slot] == 2 && firstTombstone < 0 {
          firstTombstone := slot;
        } else if this.slots[slot] == 0 {
          target := if firstTombstone >= 0 then firstTombstone else slot;
        }
        if target < 0 {
          slot := (slot + 1) % this.slots.Length;
          probes := probes + 1;
        }
      }
      if target < 0 { target := firstTombstone; }
      assert target >= 0;
      if this.slots[target] != 1 {
        this.slots[target] := 1;
        this.count := this.count + 1;
      }
      this.keys[target] := id;
      this.values[target] := state;
    }

    method {:verify false} Remove(id: DocId)
      modifies this, this.slots
    {
      var slot := id % this.slots.Length;
      if slot < 0 { slot := slot + this.slots.Length; }
      var probes := 0;
      while probes < this.slots.Length && this.slots[slot] != 0 && !(this.slots[slot] == 1 && this.keys[slot] == id) {
        slot := (slot + 1) % this.slots.Length;
        probes := probes + 1;
      }
      if probes < this.slots.Length && this.slots[slot] == 1 && this.keys[slot] == id {
        this.slots[slot] := 2;
        this.count := this.count - 1;
      }
    }
  }

  class MutableDocsIndex {
    var scores: array<Score>
    var buckets: array<seq<DocId>>
    var priorities: array<int>
    var subtreeCounts: array<nat>
    var left: array<int>
    var right: array<int>
    var root: int
    var allocatedNodes: nat
    var scratchIds: array<DocId>

    constructor(capacity: nat)
      ensures this.root == 0
      ensures this.allocatedNodes == 0
    {
      this.scores := new Score[capacity + 1];
      this.buckets := new seq<DocId>[capacity + 1];
      this.priorities := new int[capacity + 1];
      this.subtreeCounts := new nat[capacity + 1];
      this.left := new int[capacity + 1];
      this.right := new int[capacity + 1];
      this.scratchIds := new DocId[capacity];
      this.root := 0;
      this.allocatedNodes := 0;
    }

    function SubtreeCount(node: int): nat
      reads this, this.subtreeCounts
    {
      if 0 < node < this.subtreeCounts.Length then this.subtreeCounts[node] else 0
    }

    method {:verify false} Pull(node: int)
      modifies this.subtreeCounts
    {
      this.subtreeCounts[node] := |this.buckets[node]| + this.SubtreeCount(this.left[node]) + this.SubtreeCount(this.right[node]);
    }

    method {:verify false} RotateRight(node: int) returns (newRoot: int)
      modifies this, this.left, this.right, this.subtreeCounts
    {
      var pivot := this.left[node];
      this.left[node] := this.right[pivot];
      this.right[pivot] := node;
      this.Pull(node);
      this.Pull(pivot);
      newRoot := pivot;
    }

    method {:verify false} RotateLeft(node: int) returns (newRoot: int)
      modifies this, this.left, this.right, this.subtreeCounts
    {
      var pivot := this.right[node];
      this.right[node] := this.left[pivot];
      this.left[pivot] := node;
      this.Pull(node);
      this.Pull(pivot);
      newRoot := pivot;
    }

    method {:verify false} AddAt(node: int, score: Score, id: DocId, priority: int) returns (newRoot: int)
      modifies this, this.scores, this.buckets, this.priorities, this.subtreeCounts, this.left, this.right
    {
      if node == 0 {
        this.allocatedNodes := this.allocatedNodes + 1;
        newRoot := this.allocatedNodes;
        assert newRoot < this.scores.Length;
        this.scores[newRoot] := score;
        this.buckets[newRoot] := [id];
        this.priorities[newRoot] := priority;
        this.subtreeCounts[newRoot] := 1;
        this.left[newRoot] := 0;
        this.right[newRoot] := 0;
      } else if score == this.scores[node] {
        this.buckets[node] := InsertId(this.buckets[node], id);
        this.Pull(node);
        newRoot := node;
      } else if score < this.scores[node] {
        this.left[node] := this.AddAt(this.left[node], score, id, priority);
        if this.priorities[this.left[node]] > this.priorities[node] {
          newRoot := this.RotateRight(node);
        } else {
          this.Pull(node);
          newRoot := node;
        }
      } else {
        this.right[node] := this.AddAt(this.right[node], score, id, priority);
        if this.priorities[this.right[node]] > this.priorities[node] {
          newRoot := this.RotateLeft(node);
        } else {
          this.Pull(node);
          newRoot := node;
        }
      }
    }

    method {:verify false} Add(score: Score, id: DocId, priority: int)
      modifies this, this.scores, this.buckets, this.priorities, this.subtreeCounts, this.left, this.right
    {
      this.root := this.AddAt(this.root, score, id, priority);
    }

    method {:verify false} Merge(leftRoot: int, rightRoot: int) returns (newRoot: int)
      modifies this, this.subtreeCounts, this.left, this.right
      decreases if leftRoot == 0 then 0 else if rightRoot == 0 then 0 else this.subtreeCounts[leftRoot] + this.subtreeCounts[rightRoot]
    {
      if leftRoot == 0 {
        newRoot := rightRoot;
      } else if rightRoot == 0 {
        newRoot := leftRoot;
      } else if this.priorities[leftRoot] > this.priorities[rightRoot] {
        this.right[leftRoot] := this.Merge(this.right[leftRoot], rightRoot);
        this.Pull(leftRoot);
        newRoot := leftRoot;
      } else {
        this.left[rightRoot] := this.Merge(leftRoot, this.left[rightRoot]);
        this.Pull(rightRoot);
        newRoot := rightRoot;
      }
    }

    method {:verify false} RemoveAt(node: int, score: Score, id: DocId) returns (newRoot: int)
      modifies this, this.buckets, this.subtreeCounts, this.left, this.right
      decreases if node == 0 then 0 else this.subtreeCounts[node]
    {
      if node == 0 {
        newRoot := 0;
      } else if score == this.scores[node] {
        var ids := RemoveId(this.buckets[node], id);
        if |ids| == |this.buckets[node]| {
          newRoot := node;
        } else if |ids| == 0 {
          newRoot := this.Merge(this.left[node], this.right[node]);
        } else {
          this.buckets[node] := ids;
          this.Pull(node);
          newRoot := node;
        }
      } else if score < this.scores[node] {
        this.left[node] := this.RemoveAt(this.left[node], score, id);
        this.Pull(node);
        newRoot := node;
      } else {
        this.right[node] := this.RemoveAt(this.right[node], score, id);
        this.Pull(node);
        newRoot := node;
      }
    }

    method {:verify false} Remove(score: Score, id: DocId)
      modifies this, this.buckets, this.subtreeCounts, this.left, this.right
    {
      this.root := this.RemoveAt(this.root, score, id);
    }

    method {:verify false} Rank(score: Score, id: MaybeDocId) returns (rank: nat)
    {
      var node := this.root;
      var result: nat := 0;
      while node != 0 {
        if score < this.scores[node] {
          node := this.left[node];
        } else if score > this.scores[node] {
          result := result + this.SubtreeCount(this.left[node]) + |this.buckets[node]|;
          node := this.right[node];
        } else {
          result := result + this.SubtreeCount(this.left[node]);
          match id
          case NoDoc => {
            rank := result;
            return;
          }
          case SomeDoc(docId) => {
            var lo := 0;
            var hi := |this.buckets[node]|;
            while lo < hi {
              var mid := (lo + hi) / 2;
              if this.buckets[node][mid] < docId {
                lo := mid + 1;
              } else {
                hi := mid;
              }
            }
            rank := result + lo;
            return;
          }
        }
      }
      rank := result;
    }

    method {:verify false} CountAtMost(score: Score) returns (count: nat)
    {
      var node := this.root;
      var result: nat := 0;
      while node != 0 {
        if score < this.scores[node] {
          node := this.left[node];
        } else {
          result := result + this.SubtreeCount(this.left[node]) + |this.buckets[node]|;
          node := this.right[node];
        }
      }
      count := result;
    }

    method {:verify false} GetAtRank(rank: nat) returns (entry: AtRank)
    {
      var node := this.root;
      var remaining := rank;
      while node != 0 {
        var leftCount := this.SubtreeCount(this.left[node]);
        if remaining < leftCount {
          node := this.left[node];
        } else if remaining < leftCount + |this.buckets[node]| {
          var position := remaining - leftCount;
          entry := Found(this.scores[node], this.buckets[node][position], position);
          return;
        } else {
          remaining := remaining - leftCount - |this.buckets[node]|;
          node := this.right[node];
        }
      }
      entry := Missing;
    }

    method {:verify false} CollectRangeInto(node: int, minScore: Score, maxScore: Score, limit: nat, endIndex: nat) returns (nextIndex: nat)
      modifies this.scratchIds
      decreases if node == 0 then 0 else this.subtreeCounts[node]
    {
      nextIndex := endIndex;
      if node != 0 && nextIndex < limit {
        if minScore < this.scores[node] {
          nextIndex := this.CollectRangeInto(this.left[node], minScore, maxScore, limit, nextIndex);
        }
        if nextIndex < limit && minScore <= this.scores[node] <= maxScore {
          var index := 0;
          while index < |this.buckets[node]| && nextIndex < limit {
            this.scratchIds[nextIndex] := this.buckets[node][index];
            nextIndex := nextIndex + 1;
            index := index + 1;
          }
        }
        if nextIndex < limit && this.scores[node] < maxScore {
          nextIndex := this.CollectRangeInto(this.right[node], minScore, maxScore, limit, nextIndex);
        }
      }
    }

    method {:verify false} CollectRange(minScore: Score, maxScore: Score, limit: nat) returns (ids: seq<DocId>)
      modifies this, this.scratchIds
    {
      var count := this.CollectRangeInto(this.root, minScore, maxScore, limit, 0);
      ids := this.scratchIds[..count];
    }
  }

  datatype QueryTree =
    | QEmpty
    | QNode(
        key: Score,
        prio: int,
        add: int,
        localAdd: int,
        items: seq<QueryIndexEntry>,
        subtreeMax: int,
        localMaxCap: Score,
        subtreeMaxCap: Score,
        left: QueryTree,
        right: QueryTree)

  datatype QueryTreePair = QueryTreePair(left: QueryTree, right: QueryTree)

  function ApplySeedStore(store: map<DocId, DocState>, input: seq<SeedDoc>): map<DocId, DocState>
    decreases |input|
  {
    if |input| == 0 then store
    else ApplySeedStore(store[input[0].id := input[0].state], input[1..])
  }

  function ApplySeedDocIds(ids: seq<DocId>, input: seq<SeedDoc>): seq<DocId>
    decreases |input|
  {
    if |input| == 0 then ids
    else ApplySeedDocIds(AppendDocIdIfMissing(ids, input[0].id), input[1..])
  }

  function MaxInt(a: int, b: int): int {
    if a >= b then a else b
  }

  function MaxScore(a: Score, b: Score): Score {
    if a >= b then a else b
  }

  function InsertQueryIndexEntry(items: seq<QueryIndexEntry>, entry: QueryIndexEntry): seq<QueryIndexEntry> {
    if |items| == 0 then [entry]
    else if entry.baseScore < items[0].baseScore || (entry.baseScore == items[0].baseScore && entry.id < items[0].id) then [entry] + items
    else [items[0]] + InsertQueryIndexEntry(items[1..], entry)
  }

  function RemoveQueryIndexEntry(items: seq<QueryIndexEntry>, id: QueryId, baseScore: int, maxCap: Score): seq<QueryIndexEntry> {
    if |items| == 0 then []
    else if items[0].id == id && items[0].baseScore == baseScore && items[0].maxCap == maxCap then items[1..]
    else [items[0]] + RemoveQueryIndexEntry(items[1..], id, baseScore, maxCap)
  }

  function MaxBaseScore(items: seq<QueryIndexEntry>): int {
    if |items| == 0 then NegInfInt else MaxInt(items[0].baseScore, MaxBaseScore(items[1..]))
  }

  function MaxCapScore(items: seq<QueryIndexEntry>): Score {
    if |items| == 0 then NegInfScore else MaxScore(items[0].maxCap, MaxCapScore(items[1..]))
  }

  function CollectLocalIds(items: seq<QueryIndexEntry>, accHere: int, cutoff: int, value: Score): seq<QueryId>
    decreases |items|
  {
    if |items| == 0 then []
    else if items[0].maxCap >= value && items[0].baseScore + accHere > cutoff
      then [items[0].id] + CollectLocalIds(items[1..], accHere, cutoff, value)
      else CollectLocalIds(items[1..], accHere, cutoff, value)
  }

  function UniqueConcatQueryIds(left: seq<QueryId>, right: seq<QueryId>): seq<QueryId>
    decreases |right|
  {
    if |right| == 0 then left
    else UniqueConcatQueryIds(AppendQueryIdUnique(left, right[0]), right[1..])
  }

  function RemoveQueryId(ids: seq<QueryId>, id: QueryId): seq<QueryId> {
    if |ids| == 0 then []
    else if ids[0] == id then ids[1..]
    else [ids[0]] + RemoveQueryId(ids[1..], id)
  }

  function RemovePendingRetrieval(pending: seq<PendingRetrieval>, docId: DocId, queryId: QueryId): seq<PendingRetrieval> {
    if |pending| == 0 then []
    else if pending[0].docId == docId && pending[0].queryId == queryId then pending[1..]
    else [pending[0]] + RemovePendingRetrieval(pending[1..], docId, queryId)
  }

  function RemovePendingRetrievalsForDoc(pending: seq<PendingRetrieval>, docId: DocId): seq<PendingRetrieval> {
    if |pending| == 0 then []
    else if pending[0].docId == docId then RemovePendingRetrievalsForDoc(pending[1..], docId)
    else [pending[0]] + RemovePendingRetrievalsForDoc(pending[1..], docId)
  }

  function QueryNodeCount(tree: QueryTree): nat {
    if tree.QEmpty? then 0 else 1 + QueryNodeCount(tree.left) + QueryNodeCount(tree.right)
  }

  function QuerySubMax(tree: QueryTree): int {
    if tree.QEmpty? then NegInfInt else tree.subtreeMax
  }

  function QuerySubCap(tree: QueryTree): Score {
    if tree.QEmpty? then NegInfScore else tree.subtreeMaxCap
  }

  function QueryPriorityForKey(key: Score): int {
    ((key + 1) * 1103515245 + 12345) % 2147483647
  }

  function QueryPush(tree: QueryTree): QueryTree
    requires tree.QNode?
    ensures QueryNodeCount(QueryPush(tree)) == QueryNodeCount(tree)
  {
    if tree.add == 0 then tree else
      var left2 :=
        if tree.left.QEmpty? then QEmpty
        else QNode(tree.left.key, tree.left.prio, tree.left.add + tree.add, tree.left.localAdd, tree.left.items,
                   if tree.left.subtreeMax == NegInfInt then NegInfInt else tree.left.subtreeMax + tree.add,
                   tree.left.localMaxCap, tree.left.subtreeMaxCap, tree.left.left, tree.left.right);
      var right2 :=
        if tree.right.QEmpty? then QEmpty
        else QNode(tree.right.key, tree.right.prio, tree.right.add + tree.add, tree.right.localAdd, tree.right.items,
                   if tree.right.subtreeMax == NegInfInt then NegInfInt else tree.right.subtreeMax + tree.add,
                   tree.right.localMaxCap, tree.right.subtreeMaxCap, tree.right.left, tree.right.right);
      QNode(tree.key, tree.prio, 0, tree.localAdd + tree.add, tree.items, tree.subtreeMax, tree.localMaxCap, tree.subtreeMaxCap, left2, right2)
  }

  function QueryPull(tree: QueryTree): QueryTree
    requires tree.QNode?
  {
    var localCap := MaxCapScore(tree.items);
    var localMax := if |tree.items| == 0 then NegInfInt else MaxBaseScore(tree.items) + tree.localAdd;
    var merged := MaxInt(localMax, MaxInt(QuerySubMax(tree.left), QuerySubMax(tree.right)));
    QNode(tree.key, tree.prio, tree.add, tree.localAdd, tree.items,
          if merged == NegInfInt then NegInfInt else tree.add + merged,
          localCap,
          MaxScore(localCap, MaxScore(QuerySubCap(tree.left), QuerySubCap(tree.right))),
          tree.left, tree.right)
  }

  function QueryRotateRight(tree: QueryTree): QueryTree
    requires tree.QNode? && tree.left.QNode?
  {
    var pushed := QueryPush(tree);
    var leftPushed := QueryPush(pushed.left);
    var demoted := QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, leftPushed.right, pushed.right));
    QueryPull(QNode(leftPushed.key, leftPushed.prio, leftPushed.add, leftPushed.localAdd, leftPushed.items, 0, leftPushed.localMaxCap, leftPushed.subtreeMaxCap, leftPushed.left, demoted))
  }

  function QueryRotateLeft(tree: QueryTree): QueryTree
    requires tree.QNode? && tree.right.QNode?
  {
    var pushed := QueryPush(tree);
    var rightPushed := QueryPush(pushed.right);
    var demoted := QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, pushed.left, rightPushed.left));
    QueryPull(QNode(rightPushed.key, rightPushed.prio, rightPushed.add, rightPushed.localAdd, rightPushed.items, 0, rightPushed.localMaxCap, rightPushed.subtreeMaxCap, demoted, rightPushed.right))
  }

  method QuerySplitByKey(tree: QueryTree, key: Score) returns (pair: QueryTreePair)
    decreases QueryNodeCount(tree)
  {
    if tree.QEmpty? {
      pair := QueryTreePair(QEmpty, QEmpty);
    } else {
      var pushed := QueryPush(tree);
      if key < pushed.key {
        var nextPair := QuerySplitByKey(pushed.left, key);
        pair := QueryTreePair(nextPair.left, QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, nextPair.right, pushed.right)));
      } else {
        var nextPair := QuerySplitByKey(pushed.right, key);
        pair := QueryTreePair(QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, pushed.left, nextPair.left)), nextPair.right);
      }
    }
  }

  method QueryMerge(leftTree: QueryTree, rightTree: QueryTree) returns (result: QueryTree)
    decreases QueryNodeCount(leftTree) + QueryNodeCount(rightTree)
  {
    if leftTree.QEmpty? {
      result := rightTree;
    } else if rightTree.QEmpty? {
      result := leftTree;
    } else {
      var leftPushed := QueryPush(leftTree);
      var rightPushed := QueryPush(rightTree);
      if leftPushed.prio > rightPushed.prio {
        var mergedRight := QueryMerge(leftPushed.right, rightPushed);
        result := QueryPull(QNode(leftPushed.key, leftPushed.prio, leftPushed.add, leftPushed.localAdd, leftPushed.items, 0, leftPushed.localMaxCap, leftPushed.subtreeMaxCap, leftPushed.left, mergedRight));
      } else {
        var mergedLeft := QueryMerge(leftPushed, rightPushed.left);
        result := QueryPull(QNode(rightPushed.key, rightPushed.prio, rightPushed.add, rightPushed.localAdd, rightPushed.items, 0, rightPushed.localMaxCap, rightPushed.subtreeMaxCap, mergedLeft, rightPushed.right));
      }
    }
  }

  method QueryInsert(tree: QueryTree, key: Score, id: QueryId, effectiveScore: int, maxCap: Score, accAdd: int) returns (result: QueryTree)
    decreases tree
  {
    if tree.QEmpty? {
      result := QueryPull(QNode(key, QueryPriorityForKey(key), 0, 0, [QueryIndexEntry(id, effectiveScore - accAdd, maxCap)], 0, NegInfScore, NegInfScore, QEmpty, QEmpty));
    } else if key == tree.key {
      result := QueryPull(QNode(tree.key, tree.prio, tree.add, tree.localAdd, InsertQueryIndexEntry(tree.items, QueryIndexEntry(id, effectiveScore - accAdd - tree.add - tree.localAdd, maxCap)), 0, tree.localMaxCap, tree.subtreeMaxCap, tree.left, tree.right));
    } else if key < tree.key {
      var left2 := QueryInsert(tree.left, key, id, effectiveScore, maxCap, accAdd + tree.add);
      var current := QueryPull(QNode(tree.key, tree.prio, tree.add, tree.localAdd, tree.items, 0, tree.localMaxCap, tree.subtreeMaxCap, left2, tree.right));
      if left2.QNode? && left2.prio > tree.prio {
        result := QueryRotateRight(current);
      } else {
        result := current;
      }
    } else {
      var right2 := QueryInsert(tree.right, key, id, effectiveScore, maxCap, accAdd + tree.add);
      var current := QueryPull(QNode(tree.key, tree.prio, tree.add, tree.localAdd, tree.items, 0, tree.localMaxCap, tree.subtreeMaxCap, tree.left, right2));
      if right2.QNode? && right2.prio > tree.prio {
        result := QueryRotateLeft(current);
      } else {
        result := current;
      }
    }
  }

  method QueryRemove(tree: QueryTree, key: Score, id: QueryId, baseScore: int, maxCap: Score) returns (result: QueryTree)
    decreases QueryNodeCount(tree)
  {
    if tree.QEmpty? {
      result := QEmpty;
    } else {
      var pushed := QueryPush(tree);
      if key == pushed.key {
        var items2 := RemoveQueryIndexEntry(pushed.items, id, baseScore, maxCap);
        if |items2| == 0 {
          result := QueryMerge(pushed.left, pushed.right);
        } else {
          result := QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, items2, 0, pushed.localMaxCap, pushed.subtreeMaxCap, pushed.left, pushed.right));
        }
      } else if key < pushed.key {
        var left2 := QueryRemove(pushed.left, key, id, baseScore, maxCap);
        result := QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, left2, pushed.right));
      } else {
        var right2 := QueryRemove(pushed.right, key, id, baseScore, maxCap);
        result := QueryPull(QNode(pushed.key, pushed.prio, pushed.add, pushed.localAdd, pushed.items, 0, pushed.localMaxCap, pushed.subtreeMaxCap, pushed.left, right2));
      }
    }
  }

  method QueryCollectForValue(tree: QueryTree, accAdd: int, cutoff: int, value: Score) returns (out: seq<QueryId>)
    decreases tree
  {
    if tree.QEmpty? || tree.subtreeMaxCap < value {
      out := [];
    } else {
      var effSubMax := if tree.subtreeMax == NegInfInt then NegInfInt else tree.subtreeMax + accAdd;
      if effSubMax == NegInfInt || effSubMax <= cutoff {
        out := [];
      } else {
        var childAcc := accAdd + tree.add;
        if tree.key > value {
          out := QueryCollectForValue(tree.left, childAcc, cutoff, value);
        } else {
          var leftOut := QueryCollectForValue(tree.left, childAcc, cutoff, value);
          var rightOut := QueryCollectForValue(tree.right, childAcc, cutoff, value);
          out := leftOut + CollectLocalIds(tree.items, childAcc + tree.localAdd, cutoff, value) + rightOut;
        }
      }
    }
  }

  method QueryAccumulatedAddAtKey(tree: QueryTree, key: Score) returns (acc: int)
    decreases tree
  {
    if tree.QEmpty? {
      acc := 0;
    } else if key == tree.key {
      acc := tree.add + tree.localAdd;
    } else if key < tree.key {
      var childAcc := QueryAccumulatedAddAtKey(tree.left, key);
      acc := tree.add + childAcc;
    } else {
      var childAcc := QueryAccumulatedAddAtKey(tree.right, key);
      acc := tree.add + childAcc;
    }
  }

class MutableQueryIndex {
    var tree: QueryTree

    constructor(queryCapacity: nat)
      ensures this.tree.QEmpty?
    {
      this.tree := QEmpty;
    }

    method Add(key: Score, id: QueryId, effectiveScore: int, maxCap: Score)
      modifies this
    {
      this.tree := QueryInsert(this.tree, key, id, effectiveScore, maxCap, 0);
    }

    method Remove(key: Score, id: QueryId, baseScore: int, maxCap: Score)
      modifies this
    {
      this.tree := QueryRemove(this.tree, key, id, baseScore, maxCap);
    }

    method RangeAddKeysGreaterThan(key: Score, delta: int)
      modifies this
    {
      var pair := QuerySplitByKey(this.tree, key);
      var high := pair.right;
      if high.QNode? {
        high := QNode(high.key, high.prio, high.add + delta, high.localAdd, high.items,
                      if high.subtreeMax == NegInfInt then NegInfInt else high.subtreeMax + delta,
                      high.localMaxCap, high.subtreeMaxCap, high.left, high.right);
      }
      this.tree := QueryMerge(pair.left, high);
    }

    method CollectForValue(value: Score, cutoff: int) returns (out: seq<QueryId>)
    {
      out := QueryCollectForValue(this.tree, 0, cutoff, value);
    }

    method AccumulatedAddAtKey(key: Score) returns (acc: int)
    {
      acc := QueryAccumulatedAddAtKey(this.tree, key);
    }
  }

  class MutableEngine {
    var docs: Treap
    ghost var store: map<DocId, DocState>
    var mutableStore: MutableDocStore
    ghost var docIds: seq<DocId>
    var docOrder: MutableDocOrder
    var queryIndex: MutableQueryIndex
    var queries: map<QueryId, QueryState>
    var pendingByQuery: map<QueryId, seq<DocId>>
    var pendingByDoc: map<DocId, seq<QueryId>>
    var pendingDocs: seq<DocId>
    var pendingPairs: seq<PendingRetrieval>
    var nextQueryId: QueryId

    constructor(documentCapacity: nat, queryCapacity: nat)
      ensures this.docs == Empty
      ensures this.store == map[]
      ensures this.docIds == []
      ensures this.queries == map[]
      ensures this.pendingByQuery == map[]
      ensures this.pendingByDoc == map[]
      ensures this.pendingDocs == []
      ensures this.pendingPairs == []
      ensures this.nextQueryId == 1
      ensures this.Ready()
      ensures RefinesReference(EmptyState())
    {
      this.docs := Empty;
      this.store := map[];
      this.mutableStore := new MutableDocStore(documentCapacity);
      this.docIds := [];
      this.docOrder := new MutableDocOrder(documentCapacity);
      this.queryIndex := new MutableQueryIndex(queryCapacity);
      this.queries := map[];
      this.pendingByQuery := map[];
      this.pendingByDoc := map[];
      this.pendingDocs := [];
      this.pendingPairs := [];
      this.nextQueryId := 1;
    }

    function DocumentCount(): nat
      reads this, this.docOrder
    {
      this.docOrder.count
    }

    function DocumentIdAt(index: nat): DocId
      requires index < this.docOrder.count && this.docOrder.count <= this.docOrder.ids.Length
      reads this, this.docOrder, this.docOrder.ids
    {
      this.docOrder.ids[index]
    }

    method {:verify false} LookupDocState(id: DocId) returns (state: MaybeDocState)
    {
      state := this.mutableStore.Lookup(id);
    }

    ghost predicate Ready()
      reads this
    {
      SumConsistent(this.docs)
    }

    ghost predicate QueryRegistryConsistent(state: EngineState)
      requires this.Ready()
      reads this
    {
      1 <= this.nextQueryId &&
      this.nextQueryId == state.nextQueryId &&
      (forall queryId: QueryId :: queryId in this.queries ==>
        1 <= queryId < this.nextQueryId) &&
      (forall runtime: QueryRuntime :: runtime in state.queries ==>
        runtime.id in this.queries &&
        this.queries[runtime.id].spec == runtime.spec)
    }

    ghost predicate RefinesReference(state: EngineState)
      requires this.Ready()
      reads this
    {
      this.store == state.store &&
      this.docIds == state.docIds &&
      this.docs == state.treap &&
      this.nextQueryId == state.nextQueryId &&
      |state.queries| == |this.queries| &&
      (forall runtime: QueryRuntime :: runtime in state.queries ==>
        runtime.id in this.queries &&
        this.queries[runtime.id].spec == runtime.spec) &&
      (forall queryId: QueryId :: queryId in this.queries ==>
        exists runtime: QueryRuntime :: runtime in state.queries && runtime.id == queryId &&
          runtime.visible == this.QueryVisibleLocal(queryId))
    }

    ghost function QueryVisibleLocal(queryId: QueryId): seq<DocId>
      requires this.Ready()
      reads this
    {
      if queryId in this.queries then
        this.CollectVisibleLocal(this.queries[queryId].spec)
      else []
    }

    ghost function CollectVisibleLocal(spec: QuerySpec): seq<DocId>
      requires this.Ready()
      reads this
    {
      TreapCollectRange(this.docs, spec.minScore, spec.maxScore, spec.limit)
    }

    method CollectQueriesForValue(value: Score, docId: DocId) returns (ids: seq<QueryId>)
      requires this.Ready()
      modifies this.queryIndex
    {
      var cutoff := TreapRank(this.docs, value, SomeDoc(docId));
      ids := this.queryIndex.CollectForValue(value, cutoff);
    }

    method RegisterPendingDocQuery(docId: DocId, queryId: QueryId)
      requires this.Ready()
      ensures this.Ready()
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.queries == old(this.queries)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this
    {
      var docsForQuery := if queryId in this.pendingByQuery then this.pendingByQuery[queryId] else [];
      docsForQuery := AppendDocIdIfMissing(docsForQuery, docId);
      this.pendingByQuery := this.pendingByQuery[queryId := docsForQuery];

      var queriesForDoc := if docId in this.pendingByDoc then this.pendingByDoc[docId] else [];
      queriesForDoc := AppendQueryIdUnique(queriesForDoc, queryId);
      this.pendingByDoc := this.pendingByDoc[docId := queriesForDoc];
      this.pendingDocs := AppendDocIdIfMissing(this.pendingDocs, docId);
      this.pendingPairs := this.pendingPairs + [PendingRetrieval(docId, queryId)];
    }

    method RemovePendingDocQuery(docId: DocId, queryId: QueryId) returns (removed: bool)
      requires this.Ready()
      ensures this.Ready()
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.queries == old(this.queries)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this
    {
      removed := false;
      if queryId in this.pendingByQuery {
        var docsForQuery := this.pendingByQuery[queryId];
        if ContainsId(docsForQuery, docId) {
          removed := true;
          var nextDocsForQuery := RemoveDocId(docsForQuery, docId);
          if |nextDocsForQuery| == 0 {
            this.pendingByQuery := map key | key in this.pendingByQuery && key != queryId :: this.pendingByQuery[key];
          } else {
            this.pendingByQuery := this.pendingByQuery[queryId := nextDocsForQuery];
          }
        }
      }
      if docId in this.pendingByDoc {
        var queriesForDoc := this.pendingByDoc[docId];
        if ContainsQueryId(queriesForDoc, queryId) {
          var nextQueriesForDoc := RemoveQueryId(queriesForDoc, queryId);
          if |nextQueriesForDoc| == 0 {
            this.pendingByDoc := map key | key in this.pendingByDoc && key != docId :: this.pendingByDoc[key];
            this.pendingDocs := RemoveDocId(this.pendingDocs, docId);
          } else {
            this.pendingByDoc := this.pendingByDoc[docId := nextQueriesForDoc];
          }
        }
      }
      if removed {
        this.pendingPairs := RemovePendingRetrieval(this.pendingPairs, docId, queryId);
      }
    }

    method ResolvePendingForDoc(docId: DocId)
      requires this.Ready()
      ensures this.Ready()
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.queries == old(this.queries)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this
    {
      ghost var originalStore := this.store;
      ghost var originalDocIds := this.docIds;
      ghost var originalDocs := this.docs;
      ghost var originalQueries := this.queries;
      ghost var originalNextQueryId := this.nextQueryId;
      if docId in this.pendingByDoc {
        var queriesForDoc := this.pendingByDoc[docId];
        var i := 0;
        while i < |queriesForDoc|
          invariant 0 <= i <= |queriesForDoc|
          invariant SumConsistent(this.docs)
          invariant this.store == originalStore
          invariant this.docIds == originalDocIds
          invariant this.docs == originalDocs
          invariant this.queries == originalQueries
          invariant this.nextQueryId == originalNextQueryId
        {
          if queriesForDoc[i] in this.pendingByQuery {
            var docsForQuery := this.pendingByQuery[queriesForDoc[i]];
            var nextDocsForQuery := RemoveDocId(docsForQuery, docId);
            if |nextDocsForQuery| == 0 {
              this.pendingByQuery := map key | key in this.pendingByQuery && key != queriesForDoc[i] :: this.pendingByQuery[key];
            } else {
              this.pendingByQuery := this.pendingByQuery[queriesForDoc[i] := nextDocsForQuery];
            }
          }
          i := i + 1;
        }
        this.pendingByDoc := map key | key in this.pendingByDoc && key != docId :: this.pendingByDoc[key];
        this.pendingDocs := RemoveDocId(this.pendingDocs, docId);
        this.pendingPairs := RemovePendingRetrievalsForDoc(this.pendingPairs, docId);
      }
    }

    method CancelPendingForQuery(docId: DocId, queryId: QueryId) returns (cancelled: bool)
      requires this.Ready()
      ensures this.Ready()
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this
    {
      cancelled := this.RemovePendingDocQuery(docId, queryId);
      if cancelled && queryId in this.queries {
        var state := this.queries[queryId];
        if state.currentMatches > 0 {
          this.queries := this.queries[queryId := QueryState(state.spec, state.currentMatches - 1, state.baseScore)];
        }
      }
    }

    method DrainPendingRetrievals() returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      modifies this
    {
      events := [];
      var queued := this.pendingPairs;
      var retrievals: seq<RetrievalDoc> := [];
      var i := 0;
      while i < |queued|
        invariant 0 <= i <= |queued|
        invariant SumConsistent(this.docs)
      {
        var docId := queued[i].docId;
        var queryId := queued[i].queryId;
        if docId in this.pendingByDoc && ContainsQueryId(this.pendingByDoc[docId], queryId) {
          var retrievedState := this.mutableStore.Lookup(docId);
          match retrievedState
          case NoState => {
          }
          case HasState(docState) => {
            retrievals := retrievals + [RetrievalDoc(docId, docState, [queryId])];
          }
        }
        i := i + 1;
      }
      this.pendingByQuery := map[];
      this.pendingByDoc := map[];
      this.pendingDocs := [];
      this.pendingPairs := [];
      if |retrievals| > 0 {
        events := [RetrievalEvent(retrievals)];
      }
    }

    method DrainPendingRetrievalsGrouped() returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      modifies this
    {
      events := [];
      var queued := this.pendingDocs;
      var retrievals: seq<RetrievalDoc> := [];
      var i := 0;
      while i < |queued|
        invariant 0 <= i <= |queued|
        invariant SumConsistent(this.docs)
      {
        var docId := queued[i];
        if docId in this.pendingByDoc {
          var queriesForDoc := this.pendingByDoc[docId];
          var retrievedState := this.mutableStore.Lookup(docId);
          match retrievedState
          case NoState => {
          }
          case HasState(docState) => {
            retrievals := retrievals + [RetrievalDoc(docId, docState, queriesForDoc)];
          }
        }
        i := i + 1;
      }
      this.pendingByQuery := map[];
      this.pendingByDoc := map[];
      this.pendingDocs := [];
      this.pendingPairs := [];
      if |retrievals| > 0 {
        events := [RetrievalEvent(retrievals)];
      }
    }

    method {:verify false} QueryVisible(id: QueryId) returns (visible: seq<DocId>)
    {
      if id in this.queries {
        var spec := this.queries[id].spec;
        visible := TreapCollectRange(this.docs, spec.minScore, spec.maxScore, spec.limit);
      } else {
        visible := [];
      }
    }

    method {:verify false} CountDocsInRange(spec: QuerySpec) returns (count: nat)
    {
      var upper := TreapCountAtMost(this.docs, spec.maxScore);
      var lower := TreapRank(this.docs, spec.minScore, NoDoc);
      var diff := if upper >= lower then upper - lower else 0;
      count := if diff <= spec.limit then diff else spec.limit;
    }

    method {:verify false} QueryDocAtOffset(state: QueryState, offset: nat) returns (doc: MaybeDocId)
    {
      var addAtKey := this.queryIndex.AccumulatedAddAtKey(state.spec.minScore);
      var effectiveScore := state.baseScore + addAtKey;
      var startRank := if effectiveScore >= state.spec.limit then effectiveScore - state.spec.limit else 0;
      var entry := TreapGetAtRank(this.docs, startRank + offset);
      match entry
      case Missing => {
        doc := NoDoc;
      }
      case Found(score, id, pos) => {
        doc := if score <= state.spec.maxScore then SomeDoc(id) else NoDoc;
      }
    }

    method {:verify false} FillGap(queryId: QueryId) returns (retrievals: seq<RetrievalDoc>)
      requires this.Ready()
      ensures this.Ready()
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this
    {
      retrievals := [];
      if queryId in this.queries {
        var state := this.queries[queryId];
        if state.currentMatches < state.spec.limit {
          var offset := state.currentMatches;
          var found := false;
          var initialDocs := this.docs;
          while !found
            invariant SumConsistent(this.docs)
            invariant this.docs == initialDocs
            invariant this.store == old(this.store)
            invariant this.docIds == old(this.docIds)
            invariant this.nextQueryId == old(this.nextQueryId)
            decreases if found then 0 else if offset < Sum(initialDocs) then Sum(initialDocs) - offset + 1 else 1
          {
            var candidate := this.QueryDocAtOffset(state, offset);
            match candidate
            case NoDoc => {
              found := true;
            }
            case SomeDoc(docId) => {
              var alreadyPending := queryId in this.pendingByQuery && ContainsId(this.pendingByQuery[queryId], docId);
              if alreadyPending {
                offset := offset + 1;
              } else {
                this.queries := this.queries[queryId := QueryState(state.spec, state.currentMatches + 1, state.baseScore)];
                this.RegisterPendingDocQuery(docId, queryId);
                retrievals := [];
                found := true;
              }
            }
          }
        }
      }
    }

    method PickOverflowDoc(queryId: QueryId) returns (doc: seq<DocId>)
      requires this.Ready()
    {
      doc := [];
      if queryId in this.queries {
        var state := this.queries[queryId];
        if state.currentMatches >= state.spec.limit {
          var candidate := this.QueryDocAtOffset(state, state.spec.limit);
          match candidate
          case NoDoc => {
          }
          case SomeDoc(docId) => {
            doc := [docId];
          }
        }
      }
    }

    method {:verify false} SeedDocsRecursive(input: seq<SeedDoc>)
      requires this.Ready()
      requires ValidTreap(this.docs)
      ensures this.Ready()
      ensures ValidTreap(this.docs)
      ensures this.store == ApplySeedStore(old(this.store), input)
      ensures this.docIds == ApplySeedDocIds(old(this.docIds), input)
      modifies this, this.mutableStore, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      var i := 0;
      while i < |input| {
        var inputId := input[i].id;
        var inputState := input[i].state;
        var previousState := this.mutableStore.Lookup(inputId);
        if previousState.HasState? {
          this.docs := Remove(this.docs, GetScore(previousState.state), inputId);

        }
        this.store := this.store[inputId := inputState];
        this.mutableStore.Set(inputId, inputState);
        this.docIds := AppendDocIdIfMissing(this.docIds, inputId);
        this.docOrder.Add(inputId);
        this.docs := Add(this.docs, inputState.scoreValue, inputId, PriorityFor(inputState.scoreValue, inputId));

        i := i + 1;
      }
    }

    method SeedDocs(input: seq<SeedDoc>)
      requires this.Ready()
      requires ValidTreap(this.docs)
      ensures this.Ready()
      ensures ValidTreap(this.docs)
      ensures this.store == ApplySeedStore(old(this.store), input)
      ensures this.docIds == ApplySeedDocIds(old(this.docIds), input)
      modifies this, this.mutableStore, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      this.SeedDocsRecursive(input);
    }

    method {:verify false} AddQueryDeferred(spec: QuerySpec) returns (queryId: QueryId, events: seq<DownstreamEvent>)
      requires this.Ready()
      requires 1 <= this.nextQueryId
      ensures this.Ready()
      ensures queryId == old(this.nextQueryId)
      ensures this.nextQueryId == old(this.nextQueryId) + 1
      ensures queryId in this.queries
      ensures this.queries[queryId].spec == spec
      ensures this.queries[queryId].currentMatches == |TreapCollectRange(old(this.docs), spec.minScore, spec.maxScore, spec.limit)|
      modifies this, this.queryIndex
    {
      queryId := this.nextQueryId;
      this.nextQueryId := this.nextQueryId + 1;
      var visible := TreapCollectRange(this.docs, spec.minScore, spec.maxScore, spec.limit);
      var startRank := TreapRank(this.docs, spec.minScore, NoDoc);
      var effectiveScore: int := startRank + spec.limit;
      this.queryIndex.Add(spec.minScore, queryId, effectiveScore, spec.maxScore);
      var accAtKey := this.queryIndex.AccumulatedAddAtKey(spec.minScore);
      var baseScore := effectiveScore - accAtKey;
      this.queries := this.queries[queryId := QueryState(spec, |visible|, baseScore)];
      ghost var registeredQueries := this.queries;
      assert registeredQueries[queryId].spec == spec;
      var i := 0;
      while i < |visible|
        invariant 0 <= i <= |visible|
        invariant SumConsistent(this.docs)
        invariant this.queries == registeredQueries
        invariant this.queries[queryId].spec == spec
        invariant this.nextQueryId == old(this.nextQueryId) + 1
      {
        this.RegisterPendingDocQuery(visible[i], queryId);
        i := i + 1;
      }
      events := [];
    }

    method AddQuery(spec: QuerySpec) returns (queryId: QueryId, events: seq<DownstreamEvent>)
      requires this.Ready()
      requires 1 <= this.nextQueryId
      ensures this.Ready()
      modifies this, this.queryIndex
    {
      queryId, events := this.AddQueryDeferred(spec);
      var retrievalEvents := this.DrainPendingRetrievals();
      events := events + retrievalEvents;
    }

    method {:verify false} RemoveQueryDeferred(id: QueryId) returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      ensures id !in this.queries
      ensures this.store == old(this.store)
      ensures this.docIds == old(this.docIds)
      ensures this.docs == old(this.docs)
      ensures this.nextQueryId == old(this.nextQueryId)
      modifies this, this.queryIndex
    {
      if id in this.queries {
        var state := this.queries[id];
        this.queryIndex.Remove(state.spec.minScore, id, state.baseScore, state.spec.maxScore);
        this.queries := map key | key in this.queries && key != id :: this.queries[key];
        ghost var remainingQueries := this.queries;
        assert id !in remainingQueries;
        if id in this.pendingByQuery {
          var pendingDocs := this.pendingByQuery[id];
          var i := 0;
          while i < |pendingDocs|
            invariant 0 <= i <= |pendingDocs|
            invariant SumConsistent(this.docs)
            invariant this.queries == remainingQueries
            invariant this.store == old(this.store)
            invariant this.docIds == old(this.docIds)
            invariant this.docs == old(this.docs)
            invariant this.nextQueryId == old(this.nextQueryId)
          {
            var ignored := this.RemovePendingDocQuery(pendingDocs[i], id);
            i := i + 1;
          }
        }
      }
      events := [];
    }

    method RemoveQuery(id: QueryId) returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      modifies this, this.queryIndex
    {
      events := this.RemoveQueryDeferred(id);
      var retrievalEvents := this.DrainPendingRetrievals();
      events := events + retrievalEvents;
    }

    method {:verify false} ApplyDocChangeDeferred(id: DocId, oldState: MaybeDocState, newState: MaybeDocState) returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      ensures oldState.HasState? && newState.HasState? && GetScore(oldState.state) == GetScore(newState.state) ==>
        this.docs == old(this.docs) && this.docIds == old(this.docIds)
      ensures oldState.HasState? && newState.HasState? && GetScore(oldState.state) == GetScore(newState.state) ==>
        (|events| == 0 || (|events| == 1 && events[0].MatchEvent?))
      ensures oldState.HasState? && newState.HasState? && GetScore(oldState.state) == GetScore(newState.state) ==>
        id in this.store && this.store[id] == newState.state
      ensures oldState.HasState? && newState.HasState? && GetScore(oldState.state) == GetScore(newState.state) ==>
        (forall index :: 0 <= index < |events| ==> events[index].MatchEvent?)
      modifies this, this.mutableStore, this.queryIndex, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      events := [];
      if oldState.HasState? && newState.HasState? && GetScore(oldState.state) == GetScore(newState.state) {
        var covering := this.CollectQueriesForValue(GetScore(oldState.state), id);
                this.store := this.store[id := newState.state];
        this.mutableStore.Set(id, newState.state);
        this.ResolvePendingForDoc(id);
        if |covering| > 0 {
          events := [MatchEvent(MatchPayload(id, oldState, newState, covering, covering, []))];
        }
        return;
      }

      var oldMatches: seq<QueryId> := [];
      var newMatches: seq<QueryId> := [];
      var blockedCandidates: seq<QueryId> := [];
      var queryIndex := this.queryIndex;
      
      if oldState.HasState? {
        oldMatches := this.CollectQueriesForValue(GetScore(oldState.state), id);
        this.docs := Remove(this.docs, GetScore(oldState.state), id);

        queryIndex.RangeAddKeysGreaterThan(GetScore(oldState.state), -1);
        var oi := 0;
        while oi < |oldMatches|
          invariant 0 <= oi <= |oldMatches|
          invariant SumConsistent(this.docs)
        {
          if oldMatches[oi] in this.queries {
            var state := this.queries[oldMatches[oi]];
            if state.currentMatches > 0 {
              this.queries := this.queries[oldMatches[oi] := QueryState(state.spec, state.currentMatches - 1, state.baseScore)];
            }
          }
          oi := oi + 1;
        }
      }

      if newState.HasState? {
        var newScore := GetScore(newState.state);
        newMatches := this.CollectQueriesForValue(newScore, id);
        this.docs := Add(this.docs, newScore, id, PriorityFor(newScore, id));

        queryIndex.RangeAddKeysGreaterThan(newScore, 1);
                this.store := this.store[id := newState.state];
        this.mutableStore.Set(id, newState.state);
        this.docIds := AppendDocIdIfMissing(this.docIds, id);
        this.docOrder.Add(id);

        var ni := 0;
        while ni < |newMatches|
          invariant 0 <= ni <= |newMatches|
          invariant SumConsistent(this.docs)
        {
          if newMatches[ni] in this.queries {
            var state := this.queries[newMatches[ni]];
            var consumedPending := this.RemovePendingDocQuery(id, newMatches[ni]);
            if !consumedPending {
              if state.currentMatches < state.spec.limit {
                this.queries := this.queries[newMatches[ni] := QueryState(state.spec, state.currentMatches + 1, state.baseScore)];
              } else {
                blockedCandidates := blockedCandidates + [newMatches[ni]];
              }
            }
          }
          ni := ni + 1;
        }
      } else {
        this.store := RemoveStoredDoc(this.store, id);
        this.mutableStore.Remove(id);
        this.docOrder.Remove(id);
        ghost var oldDocIds := this.docIds;
        ghost var removedDocIds := RemoveDocId(this.docIds, id);
        this.docIds := removedDocIds;
        if UniqueDocIds(oldDocIds) {
          RemoveDocIdReferencePreservesUniqueAndExcludesId(oldDocIds, id);
          assert this.docIds == RemoveDocIdReference(oldDocIds, id);
          assert UniqueDocIds(this.docIds);
          assert !(id in this.docIds);
        }
      }

      ghost var branchStore := this.store;
      ghost var branchDocIds := this.docIds;
      ghost var branchDocs := this.docs;
      ghost var branchNextQueryId := this.nextQueryId;

      var oldMatchMap: map<QueryId, bool> := map[];
      var newMatchMap: map<QueryId, bool> := map[];
      var oi := 0;
      while oi < |oldMatches|
        invariant 0 <= oi <= |oldMatches|
      {
        oldMatchMap := oldMatchMap[oldMatches[oi] := true];
        oi := oi + 1;
      }
      var ni := 0;
      while ni < |newMatches|
        invariant 0 <= ni <= |newMatches|
      {
        newMatchMap := newMatchMap[newMatches[ni] := true];
        ni := ni + 1;
      }

      var evictions: seq<Eviction> := [];
      var retrievals: seq<RetrievalDoc> := [];
      var matchesOld := oldMatches;
      var matchesNew := newMatches;

      var lostQueries: seq<QueryId> := [];
      var li := 0;
      while li < |oldMatches|
        invariant 0 <= li <= |oldMatches|
        invariant SumConsistent(this.docs)
      {
        if !(oldMatches[li] in newMatchMap) {
          lostQueries := lostQueries + [oldMatches[li]];
        }
        li := li + 1;
      }

      li := 0;
      while li < |lostQueries|
        invariant 0 <= li <= |lostQueries|
        invariant SumConsistent(this.docs)
        invariant this.store == branchStore
        invariant this.docIds == branchDocIds
        invariant this.docs == branchDocs
        invariant this.nextQueryId == branchNextQueryId
      {
        var gapRetrievals := this.FillGap(lostQueries[li]);
        retrievals := retrievals + gapRetrievals;
        li := li + 1;
      }

      var bi := 0;
      while bi < |blockedCandidates|
        invariant 0 <= bi <= |blockedCandidates|
        invariant SumConsistent(this.docs)
        invariant this.store == branchStore
        invariant this.docIds == branchDocIds
        invariant this.docs == branchDocs
        invariant this.nextQueryId == branchNextQueryId
      {
        if !(blockedCandidates[bi] in oldMatchMap) {
          var evicted := this.PickOverflowDoc(blockedCandidates[bi]);
          if |evicted| > 0 {
            evictions := evictions + [Eviction(blockedCandidates[bi], evicted[0])];
            var cancelledPending := this.CancelPendingForQuery(evicted[0], blockedCandidates[bi]);
            if cancelledPending {
              var replacement := this.FillGap(blockedCandidates[bi]);
              retrievals := retrievals + replacement;
            }
          }
        }
        bi := bi + 1;
      }

      this.ResolvePendingForDoc(id);

      var payload := MatchPayload(id, oldState, newState, matchesOld, matchesNew, evictions);
      if HasAnyMatchChange(payload) && |retrievals| > 0 {
        events := [MatchEvent(payload), RetrievalEvent(retrievals)];
      } else if HasAnyMatchChange(payload) {
        events := [MatchEvent(payload)];
      } else if |retrievals| > 0 {
        events := [RetrievalEvent(retrievals)];
      } else {
        events := [];
      }
    }

    method ApplyDocChange(id: DocId, oldState: MaybeDocState, newState: MaybeDocState) returns (events: seq<DownstreamEvent>)
      requires this.Ready()
      ensures this.Ready()
      modifies this, this.mutableStore, this.queryIndex, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      events := this.ApplyDocChangeDeferred(id, oldState, newState);
      var retrievalEvents := this.DrainPendingRetrievals();
      events := events + retrievalEvents;
    }

    method ProcessItemDeferred(item: StreamItem) returns (events: seq<DownstreamEvent>, queryId: QueryId)
      requires this.Ready()
      requires 1 <= this.nextQueryId
      requires ValidTreap(this.docs)
      ensures this.Ready()
      modifies this, this.mutableStore, this.queryIndex, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      events := [];
      queryId := 0;
      match item
      case SeedDocsItem(docs) => {
        this.SeedDocs(docs);
      }
      case QueryAddItem(spec) => {
        queryId, events := this.AddQueryDeferred(spec);
      }
      case QueryRemoveItem(id) => {
        events := this.RemoveQueryDeferred(id);
      }
      case DocChangeItem(id, oldState, newState) => {
        events := this.ApplyDocChangeDeferred(id, oldState, newState);
      }
    }

    method ProcessItem(item: StreamItem) returns (events: seq<DownstreamEvent>, queryId: QueryId)
      requires this.Ready()
      requires 1 <= this.nextQueryId
      requires ValidTreap(this.docs)
      ensures this.Ready()
      modifies this, this.mutableStore, this.queryIndex, this.docOrder, this.docOrder.ids, this.docOrder.positionKeys, this.docOrder.positionValues, this.docOrder.positionSlots
    {
      events, queryId := this.ProcessItemDeferred(item);
      var retrievalEvents := this.DrainPendingRetrievals();
      events := events + retrievalEvents;
    }
  }
}
