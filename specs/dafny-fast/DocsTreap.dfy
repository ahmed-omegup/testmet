module FastDocsTreap {
  class DocNode {
    var score: int
    var priority: int
    var ids: array<int>
    var count: nat
    var size: nat
    var left: DocNode?
    var right: DocNode?

    constructor(score: int, id: int, priority: int) {
      this.score := score;
      this.priority := priority;
      var initialIds := new int[4];
      initialIds[0] := id;
      this.ids := initialIds;
      this.count := 1;
      this.size := 1;
      this.left := null;
      this.right := null;
    }

    method {:verify false} LowerBound(id: int) returns (position: nat) {
      var low := 0;
      var high := this.count;
      while low < high {
        var mid := (low + high) / 2;
        if this.ids[mid] < id { low := mid + 1; } else { high := mid; }
      }
      position := low;
    }

    method {:verify false} InsertId(id: int) {
      var position := this.LowerBound(id);
      if position < this.count && this.ids[position] == id { return; }
      if this.count == this.ids.Length {
        var expanded := new int[2 * this.ids.Length];
        var index := 0;
        while index < this.count {
          expanded[index] := this.ids[index];
          index := index + 1;
        }
        this.ids := expanded;
      }
      var index := this.count;
      while index > position {
        this.ids[index] := this.ids[index - 1];
        index := index - 1;
      }
      this.ids[position] := id;
      this.count := this.count + 1;
    }

    method {:verify false} RemoveId(id: int) {
      var position := this.LowerBound(id);
      if position == this.count || this.ids[position] != id { return; }
      var index := position;
      while index + 1 < this.count {
        this.ids[index] := this.ids[index + 1];
        index := index + 1;
      }
      this.count := this.count - 1;
    }
  }

  class DocsTreap {
    var root: DocNode?

    constructor() { this.root := null; }

    function Size(node: DocNode?): nat
      reads node
    {
      if node == null then 0 else node.size
    }

    method {:verify false} Pull(node: DocNode) {
      node.size := node.count + Size(node.left) + Size(node.right);
    }

    method {:verify false} RotateRight(node: DocNode) returns (root: DocNode) {
      var pivot := node.left;
      node.left := pivot.right;
      pivot.right := node;
      this.Pull(node);
      this.Pull(pivot);
      root := pivot;
    }

    method {:verify false} RotateLeft(node: DocNode) returns (root: DocNode) {
      var pivot := node.right;
      node.right := pivot.left;
      pivot.left := node;
      this.Pull(node);
      this.Pull(pivot);
      root := pivot;
    }

    method {:verify false} InsertAt(node: DocNode?, score: int, id: int, priority: int) returns (result: DocNode) {
      if node == null {
        result := new DocNode(score, id, priority);
      } else {
        result := node;
        if score == node.score {
          node.InsertId(id);
        } else if score < node.score {
          node.left := this.InsertAt(node.left, score, id, priority);
          if node.left.priority > node.priority { result := this.RotateRight(node); }
        } else {
          node.right := this.InsertAt(node.right, score, id, priority);
          if node.right.priority > node.priority { result := this.RotateLeft(node); }
        }
        this.Pull(result);
      }
    }

    method {:verify false} Add(score: int, id: int) {
      var priority := ((score + 1) * 1103515245 + (id + 1) * 12345) % 2147483647;
      this.root := this.InsertAt(this.root, score, id, priority);
    }

    method {:verify false} Merge(left: DocNode?, right: DocNode?) returns (result: DocNode?) {
      if left == null { result := right; }
      else if right == null { result := left; }
      else if left.priority > right.priority {
        left.right := this.Merge(left.right, right);
        this.Pull(left);
        result := left;
      } else {
        right.left := this.Merge(left, right.left);
        this.Pull(right);
        result := right;
      }
    }

    method {:verify false} RemoveAt(node: DocNode?, score: int, id: int) returns (result: DocNode?) {
      if node == null { result := null; return; }
      if score < node.score {
        node.left := this.RemoveAt(node.left, score, id);
      } else if score > node.score {
        node.right := this.RemoveAt(node.right, score, id);
      } else {
        node.RemoveId(id);
        if node.count == 0 { result := this.Merge(node.left, node.right); return; }
      }
      this.Pull(node);
      result := node;
    }

    method {:verify false} Remove(score: int, id: int) {
      this.root := this.RemoveAt(this.root, score, id);
    }

    method {:verify false} Rank(score: int, hasId: bool, id: int) returns (rank: nat) {
      var node := this.root;
      rank := 0;
      while node != null {
        if score < node.score {
          node := node.left;
        } else if score > node.score {
          rank := rank + Size(node.left) + node.count;
          node := node.right;
        } else {
          rank := rank + Size(node.left);
          if hasId {
            var position := node.LowerBound(id);
            rank := rank + position;
          }
          return;
        }
      }
    }

    method {:verify false} CountAtMost(score: int) returns (count: nat) {
      var node := this.root;
      count := 0;
      while node != null {
        if score < node.score {
          node := node.left;
        } else {
          count := count + Size(node.left) + node.count;
          node := node.right;
        }
      }
    }

    method {:verify false} CollectInto(node: DocNode?, minScore: int, maxScore: int, output: array<int>, used: nat) returns (next: nat) {
      next := used;
      if node == null || next == output.Length { return; }
      if minScore < node.score {
        next := this.CollectInto(node.left, minScore, maxScore, output, next);
      }
      if minScore <= node.score <= maxScore {
        var index := 0;
        while index < node.count && next < output.Length {
          output[next] := node.ids[index];
          next := next + 1;
          index := index + 1;
        }
      }
      if node.score < maxScore && next < output.Length {
        next := this.CollectInto(node.right, minScore, maxScore, output, next);
      }
    }

    method {:verify false} CollectRange(minScore: int, maxScore: int, limit: nat) returns (ids: seq<int>) {
      var output := new int[limit];
      var used := this.CollectInto(this.root, minScore, maxScore, output, 0);
      ids := output[..used];
    }

    method {:verify false} GetAtRank(rank: nat) returns (found: bool, score: int, id: int) {
      var node := this.root;
      var remaining := rank;
      found, score, id := false, 0, 0;
      while node != null {
        var leftSize := Size(node.left);
        if remaining < leftSize {
          node := node.left;
        } else if remaining < leftSize + node.count {
          found, score, id := true, node.score, node.ids[remaining - leftSize];
          return;
        } else {
          remaining := remaining - leftSize - node.count;
          node := node.right;
        }
      }
    }
  }
}