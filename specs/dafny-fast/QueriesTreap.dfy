module FastQueriesTreap {
  class QueryEntry {
    var id: int
    var baseScore: int
    var maxCap: int

    constructor(id: int, baseScore: int, maxCap: int) {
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

    constructor(key: int, id: int, baseScore: int, maxCap: int) {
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

    method {:verify false} Insert(id: int, baseScore: int, maxCap: int) {
      if this.count == this.items.Length {
        var expanded := new QueryEntry?[2 * this.items.Length];
        var index := 0;
        while index < this.count {
          expanded[index] := this.items[index];
          index := index + 1;
        }
        this.items := expanded;
      }
      this.items[this.count] := new QueryEntry(id, baseScore, maxCap);
      this.count := this.count + 1;
      if baseScore > this.localMax { this.localMax := baseScore; }
      if maxCap > this.localCap { this.localCap := maxCap; }
    }

    method {:verify false} Delete(id: int) {
      var index := 0;
      while index < this.count && this.items[index].id != id { index := index + 1; }
      if index == this.count { return; }
      while index + 1 < this.count {
        this.items[index] := this.items[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
      this.items[this.count] := null;
      if this.count > 0 {
        this.localMax := this.items[0].baseScore;
        this.localCap := this.items[0].maxCap;
        index := 1;
        while index < this.count {
          var entry := this.items[index];
          if entry.baseScore > this.localMax { this.localMax := entry.baseScore; }
          if entry.maxCap > this.localCap { this.localCap := entry.maxCap; }
          index := index + 1;
        }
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