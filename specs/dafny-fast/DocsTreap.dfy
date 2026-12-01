module FastDocsTreap {
  datatype ScoreLimit = Unbounded | Bounded(score: int)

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

    ghost function Owned(node: DocNode?): set<object>
      reads node
    {
      if node == null then {} else node.owned
    }

    ghost predicate TreeStructure(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned,
        if node == null then {} else {node.ids},
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
      decreases Size(node)
    {
      node == null ||
      (node.count > 0 &&
        node.left != node && node.right != node &&
       node.SortedIds() &&
        node.size == node.count + Size(node.left) + Size(node.right) &&
        node in node.localOwned && node.ids in node.localOwned &&
        node.localOwned <= node.owned &&
        Owned(node.left) <= node.owned && Owned(node.right) <= node.owned &&
        node.owned == node.localOwned + Owned(node.left) + Owned(node.right) &&
        node.localOwned * Owned(node.left) == {} &&
        node.localOwned * Owned(node.right) == {} &&
      node !in Owned(node.left) && node.ids !in Owned(node.left) &&
      node !in Owned(node.right) && node.ids !in Owned(node.right) &&
        Owned(node.left) * Owned(node.right) == {} &&
       AboveLower(node.score, lower) &&
       BelowUpper(node.score, upper) &&
       TreeStructure(node.left, lower, Bounded(node.score)) &&
       TreeStructure(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeSizes(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(node, lower, upper)
      reads node, if node == null then {} else node.owned,
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
      decreases Size(node)
    {
      node == null ||
      (node.size == node.count + Size(node.left) + Size(node.right) &&
       TreeSizes(node.left, lower, Bounded(node.score)) &&
       TreeSizes(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeShape(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned,
        if node == null then {} else {node.ids},
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
    {
      TreeStructure(node, lower, upper) && TreeSizes(node, lower, upper)
    }

    ghost predicate TreeHeap(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      reads node, if node == null then {} else node.owned,
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
      decreases Size(node)
    {
      node == null ||
      ((node.left == null || node.left.priority <= node.priority) &&
       (node.right == null || node.right.priority <= node.priority) &&
       TreeHeap(node.left, lower, Bounded(node.score)) &&
       TreeHeap(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeInvariant(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned,
        if node == null then {} else {node.ids},
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
    {
      TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
    }

    ghost function TreeFootprint(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit): set<object>
      requires TreeShape(node, lower, upper)
      reads node, if node == null then {} else node.owned,
        if node == null then {} else {node.ids},
        if node == null || node.left == null then {} else {node.left},
        if node == null || node.right == null then {} else {node.right}
    {
      if node == null then
        {}
      else
        node.owned
    }

    method Pull(node: DocNode)
      requires node.left != node && node.right != node
      modifies node
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
    {
      node.size := node.count + Size(node.left) + Size(node.right);
    }

    method RotateRight(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.left != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeHeap(node.left, lower, Bounded(node.score))
      requires TreeHeap(node.right, Bounded(node.score), upper)
      requires node.left.priority > node.priority
      requires node.left.left == null || node.left.left.priority <= node.priority
      requires node.left.right == null || node.left.right.priority <= node.priority
      requires node.right == null || node.right.priority <= node.priority
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires node.left != node && node.left.right != node && node.right != node
      requires node.left.left != node.left
      requires node.left.right != node.left && node.right != node.left
      modifies node, node.left
      ensures root == old(node.left)
      ensures root.priority == old(node.left.priority)
      ensures root.priority > old(node.priority)
      ensures node.priority == old(node.priority)
      ensures root.left == null || root.left.priority <= old(node.priority)
      ensures root.right == null || root.right.priority <= old(node.priority)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures TreeHeap(root, lower, upper)
      ensures root.owned == old(node.owned)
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
      requires TreeHeap(node.left, lower, Bounded(node.score))
      requires TreeHeap(node.right, Bounded(node.score), upper)
      requires node.right.priority > node.priority
      requires node.right.right == null || node.right.right.priority <= node.priority
      requires node.right.left == null || node.right.left.priority <= node.priority
      requires node.left == null || node.left.priority <= node.priority
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires node.right != node && node.right.left != node && node.left != node
      requires node.right.right != node.right
      requires node.right.left != node.right && node.left != node.right
      modifies node, node.right
      ensures root == old(node.right)
      ensures root.priority == old(node.right.priority)
      ensures root.priority > old(node.priority)
      ensures node.priority == old(node.priority)
      ensures root.left == null || root.left.priority <= old(node.priority)
      ensures root.right == null || root.right.priority <= old(node.priority)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures TreeHeap(root, lower, upper)
      ensures root.owned == old(node.owned)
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
      requires TreeInvariant(node, lower, upper)
      requires AboveLower(score, lower) && BelowUpper(score, upper)
      modifies TreeFootprint(node, lower, upper)
      ensures TreeInvariant(result, lower, upper)
      ensures node != null ==> node.priority == old(node.priority)
      ensures node != null ==> node.priority == old(node.priority)
      ensures node != null ==> result.priority >= old(node.priority)
      ensures node != null && result.priority > old(node.priority) ==>
        (result.left == null || result.left.priority <= old(node.priority)) &&
        (result.right == null || result.right.priority <= old(node.priority))
      ensures node == null ==> result.left == null && result.right == null
      ensures result in old(TreeFootprint(node, lower, upper)) || fresh(result)
      ensures (forall obj :: obj in result.created ==> fresh(obj))
      ensures result.owned == old(TreeFootprint(node, lower, upper)) + result.created
      decreases Size(node)
    {
      ghost var initialFootprint := TreeFootprint(node, lower, upper);
      if node == null {
        result := new DocNode(score, id, priority);
        result.created := {result, result.ids};
        assert result.score == score;
        assert AboveLower(result.score, lower) && BelowUpper(result.score, upper);
        assert result.left == null && result.right == null;
        assert TreeStructure(result, lower, upper);
        assert result.size == result.count + Size(result.left) + Size(result.right);
        assert TreeSizes(result.left, lower, Bounded(result.score));
        assert TreeSizes(result.right, Bounded(result.score), upper);
        assert TreeHeap(result.left, lower, Bounded(result.score));
        assert TreeHeap(result.right, Bounded(result.score), upper);
        assert result.left == null && result.right == null;
        assert TreeSizes(result, lower, upper);
        assert TreeShape(result, lower, upper);
        assert TreeHeap(result, lower, upper);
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
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert TreeHeap(oldLeftNode, lower, Bounded(node.score));
          assert TreeHeap(oldRightNode, Bounded(node.score), upper);
          node.InsertId(id);
          result.created := node.created;
          assert node.localOwned == oldLocalOwned + result.created;
          assert node.ids in node.localOwned;
          assert node.owned == oldNodeOwned + result.created;
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          assert result.created * oldLeftOwned == {};
          assert result.created * oldRightOwned == {};
          assert node.left == oldLeftNode && node.right == oldRightNode;
          assert node.owned == node.localOwned + oldLeftOwned + oldRightOwned;
          assert node.left != node && node.right != node;
          assert node.localOwned * Owned(oldLeftNode) == {};
          assert node.localOwned * Owned(oldRightNode) == {};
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
          assert TreeStructure(oldLeftNode, lower, Bounded(node.score));
          assert TreeStructure(oldRightNode, Bounded(node.score), upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.right != node;
          assert node.left == oldLeftNode && node.right == oldRightNode;
          assert TreeHeap(node.left, lower, Bounded(node.score));
          assert TreeHeap(node.right, Bounded(node.score), upper);
          assert (node.left == null || node.left.priority <= node.priority);
          assert (node.right == null || node.right.priority <= node.priority);
          this.Pull(node);
          assert node.priority == old(node.priority);
          assert node.left == oldLeftNode && node.right == oldRightNode;
          assert TreeHeap(node.left, lower, Bounded(node.score));
          assert TreeHeap(node.right, Bounded(node.score), upper);
          assert (node.left == null || node.left.priority <= node.priority);
          assert (node.right == null || node.right.priority <= node.priority);
          assert TreeShape(result, lower, upper);
          assert result == node;
          assert TreeHeap(node, lower, upper);
          assert TreeHeap(result, lower, upper);
          assert result.owned == oldNodeOwned + result.created;
        } else if score < node.score {
          assert node !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert node.ids !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert TreeShape(node.right, Bounded(node.score), upper);
          var oldRightNode := node.right;
          ghost var oldParentPriority := node.priority;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftFootprint := TreeFootprint(node.left, lower, Bounded(node.score));
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          ghost var oldLeftPriority := if oldLeftNode == null then 0 else oldLeftNode.priority;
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
          assert oldLeftNode == null || oldLeftNode.priority <= oldParentPriority;
          assert TreeHeap(oldLeftNode, lower, Bounded(node.score));
          assert TreeHeap(oldRightNode, Bounded(node.score), upper);
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          var insertedLeft := this.InsertAt(oldLeftNode, score, id, priority, lower, Bounded(node.score));
          ghost var childCreated := insertedLeft.created;
          assert oldLeftNode == null ==> insertedLeft.left == null && insertedLeft.right == null;
          if oldLeftNode != null {
            assert oldLeftNode.priority == oldLeftPriority;
            assert insertedLeft.priority >= oldLeftPriority;
          }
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
          assert node.right == oldRightNode;
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert Owned(oldRightNode) == oldRightOwned;
          assert TreeHeap(oldRightNode, Bounded(node.score), upper);
          assert Owned(oldRightNode) == oldRightOwned;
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
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.left.right != node;
          assert node.right != node;
          assert node.left.left != node.left;
          assert node.left.right != node.left;
          assert node.right != node.left;
          if node.left.priority > node.priority {
            if oldLeftNode == null {
              assert insertedLeft.left == null && insertedLeft.right == null;
            } else {
              assert oldLeftPriority <= oldParentPriority;
              assert insertedLeft.priority >= oldLeftPriority;
              assert insertedLeft.priority > oldParentPriority ==> insertedLeft.left == null || insertedLeft.left.priority <= oldLeftPriority;
              assert insertedLeft.priority > oldParentPriority ==> insertedLeft.right == null || insertedLeft.right.priority <= oldLeftPriority;
            }
            assert insertedLeft.priority > oldParentPriority;
            assert insertedLeft.left == null || insertedLeft.left.priority <= oldParentPriority;
            assert insertedLeft.right == null || insertedLeft.right.priority <= oldParentPriority;
            assert TreeHeap(insertedLeft, lower, Bounded(node.score));
            assert TreeHeap(oldRightNode, Bounded(node.score), upper);
            result := this.RotateRight(node, lower, upper);
            assert result.priority > oldParentPriority;
            assert result.left == null || result.left.priority <= oldParentPriority;
            assert result.right == null || result.right.priority <= oldParentPriority;
          } else {
            assert insertedLeft.priority <= oldParentPriority;
            assert node.right == null || node.right.priority <= oldParentPriority;
            assert TreeHeap(insertedLeft, lower, Bounded(node.score));
            assert TreeHeap(node.right, Bounded(node.score), upper);
            this.Pull(node);
            assert TreeHeap(node, lower, upper);
            assert result.priority == oldParentPriority;
          }
          result.created := childCreated;
          assert TreeShape(result, lower, upper);
          assert TreeHeap(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        } else {
          assert node !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert node.ids !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert TreeShape(node.left, lower, Bounded(node.score));
          var oldLeftNode := node.left;
          ghost var oldParentPriority := node.priority;
          ghost var oldNodeOwned := node.owned;
          ghost var oldRightFootprint := TreeFootprint(node.right, Bounded(node.score), upper);
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldRightNode := node.right;
          ghost var oldRightPriority := if oldRightNode == null then 0 else oldRightNode.priority;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldRightOwned && node.ids !in oldRightOwned;
          assert oldRightNode == null || oldRightNode.priority <= oldParentPriority;
          assert TreeHeap(oldRightNode, Bounded(node.score), upper);
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          var insertedRight := this.InsertAt(oldRightNode, score, id, priority, Bounded(node.score), upper);
          ghost var childCreated := insertedRight.created;
          assert oldRightNode == null ==> insertedRight.left == null && insertedRight.right == null;
          if oldRightNode != null {
            assert oldRightNode.priority == oldRightPriority;
            assert insertedRight.priority >= oldRightPriority;
          }
          assert oldRightFootprint == oldRightOwned;
          assert insertedRight.owned == oldRightOwned + childCreated;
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
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.right != node;
          assert node.right.left != node;
          assert node.left != node;
          assert node.right.right != node.right;
          assert node.right.left != node.right;
          assert node.left != node.right;
          if node.right.priority > node.priority {
            if oldRightNode == null {
              assert insertedRight.left == null && insertedRight.right == null;
            } else {
              assert oldRightPriority <= oldParentPriority;
              assert insertedRight.priority >= oldRightPriority;
              assert insertedRight.priority > oldParentPriority ==> insertedRight.left == null || insertedRight.left.priority <= oldRightPriority;
              assert insertedRight.priority > oldParentPriority ==> insertedRight.right == null || insertedRight.right.priority <= oldRightPriority;
            }
            assert insertedRight.priority > oldParentPriority;
            assert insertedRight.left == null || insertedRight.left.priority <= oldParentPriority;
            assert insertedRight.right == null || insertedRight.right.priority <= oldParentPriority;
            assert TreeHeap(node.left, lower, Bounded(node.score));
            assert TreeHeap(insertedRight, Bounded(node.score), upper);
            result := this.RotateLeft(node, lower, upper);
            assert result.priority > oldParentPriority;
            assert result.left == null || result.left.priority <= oldParentPriority;
            assert result.right == null || result.right.priority <= oldParentPriority;
          } else {
            assert insertedRight.priority <= oldParentPriority;
            assert node.left == null || node.left.priority <= oldParentPriority;
            assert TreeHeap(node.left, lower, Bounded(node.score));
            assert TreeHeap(insertedRight, Bounded(node.score), upper);
            this.Pull(node);
            assert TreeHeap(node, lower, upper);
            assert result.priority == oldParentPriority;
          }
          result.created := childCreated;
          assert TreeShape(result, lower, upper);
          assert TreeHeap(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
        }
      }
    }

    method {:verify false} Add(score: int, id: int) {
      var priority := ((score + 1) * 1103515245 + (id + 1) * 12345) % 2147483647;
      this.root := this.InsertAt(this.root, score, id, priority, Unbounded, Unbounded);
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