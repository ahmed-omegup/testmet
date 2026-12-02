module FastQueriesTreap {
  class QueryEntry {
    var id: int
    var baseScore: int
    var maxCap: int

    constructor(id: int, baseScore: int, maxCap: int)
      ensures this.id == id && this.baseScore == baseScore && this.maxCap == maxCap
    {
      this.id, this.baseScore, this.maxCap := id, baseScore, maxCap;
    }
  }

  class QueryNode {
    var key: int
    var priority: int
    var add: int
    var localAdd: int
    var items: array<QueryEntry?>
    var count: nat
    var localMax: int
    var localCap: int
    var subtreeMax: int
    var subtreeCap: int
    var left: QueryNode?
    var right: QueryNode?

    ghost predicate BucketValid()
      reads this, this.items, this.items[..]
    {
      0 < this.items.Length && this.count <= this.items.Length &&
      (forall i: nat :: i < this.count ==> this.items[i] != null) &&
      (this.count > 0 ==>
        (forall i: nat :: i < this.count ==>
          this.items[i].baseScore <= this.localMax && this.items[i].maxCap <= this.localCap) &&
        (exists i: nat :: i < this.count && this.items[i].baseScore == this.localMax) &&
        (exists i: nat :: i < this.count && this.items[i].maxCap == this.localCap))
    }

    constructor(key: int, id: int, baseScore: int, maxCap: int)
      ensures this.BucketValid()
      ensures this.count == 1 && this.items[0] != null
      ensures this.items[0].id == id && this.items[0].baseScore == baseScore
      ensures this.items[0].maxCap == maxCap
      ensures fresh(this.items) && fresh(this.items[0])
    {
      this.key := key;
      this.priority := ((key + 1) * 1103515245 + 12345) % 2147483647;
      this.add, this.localAdd := 0, 0;
      var entries := new QueryEntry?[4];
      entries[0] := new QueryEntry(id, baseScore, maxCap);
      this.items := entries;
      this.count := 1;
      this.localMax, this.localCap := baseScore, maxCap;
      this.subtreeMax, this.subtreeCap := baseScore, maxCap;
      this.left, this.right := null, null;
    }

    method Insert(id: int, baseScore: int, maxCap: int)
      requires this.BucketValid() && this.count > 0
      modifies this, this.items
      ensures this.BucketValid()
      ensures this.count == old(this.count) + 1
      ensures this.items[..old(this.count)] == old(this.items[..this.count])
      ensures this.items[old(this.count)] != null && fresh(this.items[old(this.count)])
      ensures this.items[old(this.count)].id == id
      ensures this.items[old(this.count)].baseScore == baseScore
      ensures this.items[old(this.count)].maxCap == maxCap
      ensures this.items == old(this.items) || fresh(this.items)
      ensures this.key == old(this.key) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.add == old(this.add) && this.localAdd == old(this.localAdd)
      ensures this.subtreeMax == old(this.subtreeMax) && this.subtreeCap == old(this.subtreeCap)
    {
      ghost var maxIndex: nat :| maxIndex < this.count && this.items[maxIndex].baseScore == this.localMax;
      ghost var capIndex: nat :| capIndex < this.count && this.items[capIndex].maxCap == this.localCap;
      ghost var previousCount := this.count;
      if this.count == this.items.Length {
        var expanded := new QueryEntry?[2 * this.items.Length];
        var index := 0;
        while index < this.count
          modifies expanded
          invariant 0 <= index <= this.count
          invariant expanded.Length == 2 * this.items.Length
          invariant forall i: nat :: i < index ==> expanded[i] == this.items[i]
        {
          expanded[index] := this.items[index];
          index := index + 1;
        }
        this.items := expanded;
      }
      this.items[this.count] := new QueryEntry(id, baseScore, maxCap);
      this.count := this.count + 1;
      if baseScore > this.localMax { this.localMax := baseScore; }
      if maxCap > this.localCap { this.localCap := maxCap; }
      if baseScore <= old(this.localMax) {
        assert this.items[maxIndex].baseScore == this.localMax;
      } else {
        assert this.items[previousCount].baseScore == this.localMax;
      }
      if maxCap <= old(this.localCap) {
        assert this.items[capIndex].maxCap == this.localCap;
      } else {
        assert this.items[previousCount].maxCap == this.localCap;
      }
    }

    method {:isolate_assertions} Delete(id: int)
      requires this.BucketValid()
      modifies this, this.items
      ensures this.BucketValid()
      ensures this.items == old(this.items)
      ensures (forall i: nat :: i < old(this.count) ==> old(this.items[i].id) != id) ==>
        this.items[..this.count] == old(this.items[..this.count]) && this.count == old(this.count)
      ensures (exists i: nat :: i < old(this.count) && old(this.items[i].id) == id) ==>
        (exists i: nat :: i < old(this.count) && old(this.items[i].id) == id &&
          (forall j: nat :: j < i ==> old(this.items[j].id) != id) &&
          this.count + 1 == old(this.count) &&
          this.items[..this.count] == old(this.items[..i]) + old(this.items[i + 1..this.count]))
      ensures this.key == old(this.key) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.add == old(this.add) && this.localAdd == old(this.localAdd)
      ensures this.subtreeMax == old(this.subtreeMax) && this.subtreeCap == old(this.subtreeCap)
    {
      ghost var before := this.items[..this.count];
      var index := 0;
      while index < this.count && this.items[index].id != id
        modifies {}
        invariant 0 <= index <= this.count
        invariant forall i: nat :: i < index ==> this.items[i].id != id
      { index := index + 1; }
      if index == this.count { return; }
      ghost var removed := index;
      while index + 1 < this.count
        modifies this.items
        invariant removed <= index < this.count
        invariant forall i: nat :: i < removed ==> this.items[i] == before[i]
        invariant forall i: nat :: removed <= i < index ==> this.items[i] == before[i + 1]
        invariant forall i: nat :: index < i < this.count ==> this.items[i] == before[i]
        invariant before[removed].id == id
        invariant forall i: nat :: i < removed ==> before[i].id != id
      {
        this.items[index] := this.items[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
      this.items[this.count] := null;
      assert this.items[..this.count] == before[..removed] + before[removed + 1..];
      assert forall i: nat :: i < this.count ==> this.items[i] != null;
      if this.count > 0 {
        var maximum := this.items[0].baseScore;
        var cap := this.items[0].maxCap;
        index := 1;
        while index < this.count
          modifies {}
          invariant 1 <= index <= this.count
          invariant forall i: nat :: i < index ==>
            this.items[i].baseScore <= maximum && this.items[i].maxCap <= cap
          invariant exists i: nat :: i < index && this.items[i].baseScore == maximum
          invariant exists i: nat :: i < index && this.items[i].maxCap == cap
        {
          var entry := this.items[index];
          if entry.baseScore > maximum { maximum := entry.baseScore; }
          if entry.maxCap > cap { cap := entry.maxCap; }
          index := index + 1;
        }
        this.localMax, this.localCap := maximum, cap;
      }
    }
  }

  class QueriesTreap {
    var root: QueryNode?
    var scratch: array<int>
    var used: nat

    constructor(capacity: nat) {
      this.root := null;
      this.scratch := new int[if capacity < 8 then capacity else 8];
      this.used := 0;
    }

    method {:verify false} Pull(node: QueryNode) {
      var max := node.localMax + node.localAdd;
      var cap := node.localCap;
      if node.left != null {
        if node.left.subtreeMax > max { max := node.left.subtreeMax; }
        if node.left.subtreeCap > cap { cap := node.left.subtreeCap; }
      }
      if node.right != null {
        if node.right.subtreeMax > max { max := node.right.subtreeMax; }
        if node.right.subtreeCap > cap { cap := node.right.subtreeCap; }
      }
      node.subtreeMax, node.subtreeCap := max + node.add, cap;
    }

    method {:verify false} Push(node: QueryNode) {
      if node.add != 0 {
        if node.left != null {
          node.left.add := node.left.add + node.add;
          node.left.subtreeMax := node.left.subtreeMax + node.add;
        }
        if node.right != null {
          node.right.add := node.right.add + node.add;
          node.right.subtreeMax := node.right.subtreeMax + node.add;
        }
        node.localAdd := node.localAdd + node.add;
        node.add := 0;
      }
    }

    method {:verify false} Split(node: QueryNode?, key: int) returns (low: QueryNode?, high: QueryNode?) {
      if node == null { low, high := null, null; return; }
      this.Push(node);
      if key < node.key {
        var leftLow, leftHigh := this.Split(node.left, key);
        node.left := leftHigh;
        this.Pull(node);
        low, high := leftLow, node;
      } else {
        var rightLow, rightHigh := this.Split(node.right, key);
        node.right := rightLow;
        this.Pull(node);
        low, high := node, rightHigh;
      }
    }

    method {:verify false} Merge(left: QueryNode?, right: QueryNode?) returns (result: QueryNode?) {
      if left == null { result := right; return; }
      if right == null { result := left; return; }
      this.Push(left);
      this.Push(right);
      if left.priority > right.priority {
        left.right := this.Merge(left.right, right);
        this.Pull(left);
        result := left;
      } else {
        right.left := this.Merge(left, right.left);
        this.Pull(right);
        result := right;
      }
    }

    method {:verify false} AddAt(node: QueryNode?, key: int, id: int, effective: int, maxCap: int, accumulated: int) returns (result: QueryNode) {
      if node == null {
        result := new QueryNode(key, id, effective - accumulated, maxCap);
        return;
      }
      if key == node.key {
        node.Insert(id, effective - accumulated - node.add - node.localAdd, maxCap);
      } else if key < node.key {
        node.left := this.AddAt(node.left, key, id, effective, maxCap, accumulated + node.add);
        if node.left.priority > node.priority {
          this.Push(node);
          var pivot := node.left;
          this.Push(pivot);
          node.left := pivot.right;
          pivot.right := node;
          this.Pull(node);
          this.Pull(pivot);
          result := pivot;
          return;
        }
      } else {
        node.right := this.AddAt(node.right, key, id, effective, maxCap, accumulated + node.add);
        if node.right.priority > node.priority {
          this.Push(node);
          var pivot := node.right;
          this.Push(pivot);
          node.right := pivot.left;
          pivot.left := node;
          this.Pull(node);
          this.Pull(pivot);
          result := pivot;
          return;
        }
      }
      this.Pull(node);
      result := node;
    }

    method {:verify false} Add(key: int, id: int, effective: int, maxCap: int) {
      this.root := this.AddAt(this.root, key, id, effective, maxCap, 0);
    }

    method {:verify false} RemoveAt(node: QueryNode?, key: int, id: int) returns (result: QueryNode?) {
      if node == null { result := null; return; }
      this.Push(node);
      if key < node.key { node.left := this.RemoveAt(node.left, key, id); }
      else if key > node.key { node.right := this.RemoveAt(node.right, key, id); }
      else {
        node.Delete(id);
        if node.count == 0 { result := this.Merge(node.left, node.right); return; }
      }
      this.Pull(node);
      result := node;
    }

    method {:verify false} Remove(key: int, id: int) {
      this.root := this.RemoveAt(this.root, key, id);
    }

    method {:verify false} RangeAddKeysGreaterThan(key: int, delta: int) {
      var low, high := this.Split(this.root, key);
      if high != null {
        high.add := high.add + delta;
        high.subtreeMax := high.subtreeMax + delta;
      }
      this.root := this.Merge(low, high);
    }

    method {:verify false} AccumulatedAddAtKey(key: int) returns (accumulated: int) {
      var node := this.root;
      accumulated := 0;
      while node != null {
        accumulated := accumulated + node.add;
        if key == node.key {
          accumulated := accumulated + node.localAdd;
          return;
        } else if key < node.key {
          node := node.left;
        } else {
          node := node.right;
        }
      }
    }

    method {:verify false} CollectInto(node: QueryNode?, value: int, cutoff: int, accumulated: int) {
      if node == null || node.subtreeCap < value || node.subtreeMax + accumulated <= cutoff { return; }
      var childAdd := accumulated + node.add;
      this.CollectInto(node.left, value, cutoff, childAdd);
      if node.key <= value {
        var index := 0;
        while index < node.count {
          var item := node.items[index];
          if item.maxCap >= value && item.baseScore + childAdd + node.localAdd > cutoff {
            if this.used == this.scratch.Length {
              var expanded := new int[2 * this.scratch.Length + 1];
              var copyIndex := 0;
              while copyIndex < this.used {
                expanded[copyIndex] := this.scratch[copyIndex];
                copyIndex := copyIndex + 1;
              }
              this.scratch := expanded;
            }
            this.scratch[this.used] := item.id;
            this.used := this.used + 1;
          }
          index := index + 1;
        }
        this.CollectInto(node.right, value, cutoff, childAdd);
      }
    }

    method {:verify false} CollectForValue(value: int, cutoff: int) returns (ids: seq<int>) {
      this.used := 0;
      this.CollectInto(this.root, value, cutoff, 0);
      ids := this.scratch[..this.used];
    }
  }
}