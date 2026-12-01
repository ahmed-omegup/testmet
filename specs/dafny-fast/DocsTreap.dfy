module FastDocsTreap {
  class DocNode {
    var score: int
    var priority: int
    var ids: array<int>
    var count: nat
    var size: nat
    var left: DocNode?
    var right: DocNode?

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
      modifies this, this.ids
      ensures this.SortedIds()
      ensures id in this.ids[..this.count]
      ensures this.count == old(this.count) || this.count == old(this.count) + 1
      ensures forall existing :: existing in old(this.ids[..this.count]) ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count) + 1
      ensures this.ids.Length >= old(this.ids.Length)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> this.ids.Length > old(this.ids.Length)
      ensures (id in old(this.ids[..this.count]) || old(this.count) < old(this.ids.Length)) ==> this.ids == old(this.ids)
      ensures old(this.count) == old(this.ids.Length) && id !in old(this.ids[..this.count]) ==> fresh(this.ids)
    {
      ghost var before := this.ids[..this.count];
      var position := this.LowerBound(id);
      if position < this.count && this.ids[position] == id {
        assert this.SortedIds();
        return;
      }
      assert forall index :: 0 <= index < position ==> this.ids[index] < id;
      assert forall index :: position <= index < this.count ==> id < this.ids[index];
      var target := this.ids;
      if this.count == this.ids.Length {
        var expanded := new int[2 * this.ids.Length];
        var index := 0;
        while index < this.count
          invariant 0 <= index <= this.count <= this.ids.Length
          invariant this.ids[..this.count] == before
          invariant expanded.Length > this.count
          invariant expanded[..index] == before[..index]
        {
          expanded[index] := this.ids[index];
          index := index + 1;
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
      assert this.ids == target;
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
      ensures forall existing :: existing in old(this.ids[..this.count]) && existing != id ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count + 1 == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures this.ids == old(this.ids)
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

    constructor() { this.root := null; }

    function Size(node: DocNode?): nat
      reads node
    {
      if node == null then 0 else node.size
    }

    method Pull(node: DocNode)
      requires node.left != node && node.right != node
      modifies node
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
    {
      node.size := node.count + Size(node.left) + Size(node.right);
    }

    method RotateRight(node: DocNode) returns (root: DocNode)
      requires node.left != null
      requires node.left != node && node.left.right != node && node.right != node
      requires node.left.left != node.left
      requires node.left.right != node.left && node.right != node.left
      modifies node, node.left
      ensures root == old(node.left)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
    {
      var pivot := node.left;
      node.left := pivot.right;
      pivot.right := node;
      this.Pull(node);
      this.Pull(pivot);
      root := pivot;
    }

    method RotateLeft(node: DocNode) returns (root: DocNode)
      requires node.right != null
      requires node.right != node && node.right.left != node && node.left != node
      requires node.right.right != node.right
      requires node.right.left != node.right && node.left != node.right
      modifies node, node.right
      ensures root == old(node.right)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
    {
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