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
    ghost var created: set<object>
    ghost var retired: set<object>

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
      ensures this.owned == {this, this.ids}
      ensures this.created == {}
      ensures this.retired == {}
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
      this.created := {};
      this.retired := {};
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
      ensures this.owned == old(this.owned) - this.retired + this.created
      ensures this.retired <= old(this.owned)
      ensures this.retired == {} || this.retired == {old(this.ids)}
      ensures (forall obj :: obj in this.created ==> fresh(obj))
    {
      ghost var before := this.ids[..this.count];
      ghost var oldArray := this.ids;
      ghost var oldOwned := this.owned;
      this.created := {};
      this.retired := {};
      var position := this.LowerBound(id);
      if position < this.count && this.ids[position] == id {
        assert this.SortedIds();
        assert this.ids == old(this.ids);
        assert this.owned == old(this.owned);
        assert this.created == {};
        return;
      }
      assert forall index :: 0 <= index < position ==> this.ids[index] < id;
      assert forall index :: position <= index < this.count ==> id < this.ids[index];
      var target := this.ids;
      var grows := this.count == this.ids.Length;
      if grows {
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
      if grows {
        assert oldArray in oldOwned;
        assert fresh(target);
        this.owned := oldOwned - {oldArray} + {target};
        this.created := {target};
        this.retired := {oldArray};
        assert target !in oldOwned;
      } else {
        assert target == oldArray;
        this.owned := oldOwned;
        this.created := {};
        this.retired := {};
      }
      assert this.ids == target;
      assert oldArray == old(this.ids);
      assert oldOwned == old(this.owned);
      assert this.owned == oldOwned - this.retired + this.created;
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
      reads node, if node == null then {} else node.owned
      decreases Size(node)
    {
      node == null ||
      (node.count > 0 &&
       node.SortedIds() &&
        node in node.owned && node.ids in node.owned &&
        Owned(node.left) <= node.owned && Owned(node.right) <= node.owned &&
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
      reads node, if node == null then {} else node.owned
      decreases Size(node)
    {
      node == null ||
      (node.size == node.count + Size(node.left) + Size(node.right) &&
       TreeSizes(node.left, lower, Bounded(node.score)) &&
       TreeSizes(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeShape(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned
    {
      TreeStructure(node, lower, upper) && TreeSizes(node, lower, upper)
    }

    ghost predicate TreeHeap(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      reads node, if node == null then {} else node.owned
      decreases Size(node)
    {
      node == null ||
      ((node.left == null || node.left.priority <= node.priority) &&
       (node.right == null || node.right.priority <= node.priority) &&
       TreeHeap(node.left, lower, Bounded(node.score)) &&
       TreeHeap(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeInvariant(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned
    {
      TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
    }

    ghost function TreeFootprint(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit): set<object>
      requires TreeShape(node, lower, upper)
      reads node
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
      ensures node.ids == old(node.ids) && node.owned == old(node.owned) && node.created == old(node.created)
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
    {
      node.size := node.count + Size(node.left) + Size(node.right);
    }

    method RotateRight(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.left != null
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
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
      ensures TreeShape(root, lower, upper)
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
      assert Owned(pivot.right) * Owned(node.right) == {};
      var middle := pivot.right;
      var oldRight := node.right;
      var oldLeft := pivot.left;
      assert TreeSizes(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeSizes(oldRight, Bounded(nodeScore), upper);
      assert TreeSizes(oldLeft, lower, Bounded(pivotScore));
      assert pivot in Owned(pivot);
      assert Owned(pivot) * Owned(oldRight) == {};
      DisjointSetExcludes(Owned(pivot), Owned(oldRight), pivot);
      assert node !in Owned(oldRight) && pivot !in Owned(oldRight);
      node.left := middle;
      pivot.right := node;
      assert node.left == middle && node.right == oldRight && pivot.left == oldLeft;
      assert TreeStructure(middle, Bounded(pivotScore), Bounded(nodeScore));
      assert TreeStructure(oldRight, Bounded(nodeScore), upper);
      assert TreeStructure(oldLeft, lower, Bounded(pivotScore));
      this.Pull(node);
      node.owned := {node, node.ids} + Owned(node.left) + Owned(node.right);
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
      pivot.owned := {pivot, pivot.ids} + Owned(pivot.left) + Owned(pivot.right);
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
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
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
      ensures TreeShape(root, lower, upper)
    {
      var pivot: DocNode := node.right;
      assert TreeStructure(pivot, Bounded(node.score), upper);
      assert TreeStructure(pivot.left, Bounded(node.score), Bounded(pivot.score));
      assert TreeStructure(pivot.right, Bounded(pivot.score), upper);
      assert TreeStructure(node.left, lower, Bounded(node.score));
      var middle := pivot.left;
      var oldLeft := node.left;
      var oldRight := pivot.right;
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
      node.owned := {node, node.ids} + Owned(node.left) + Owned(node.right);
      assert TreeStructure(node, lower, Bounded(pivot.score));
      this.Pull(pivot);
      pivot.owned := {pivot, pivot.ids} + Owned(pivot.left) + Owned(pivot.right);
      root := pivot;
      assert TreeSizes(root, lower, upper);
      assert TreeStructure(root, lower, upper);
    }

    method {:isolate_assertions} InsertAt(node: DocNode?, score: int, id: int, priority: int, lower: ScoreLimit, upper: ScoreLimit) returns (result: DocNode)
      requires TreeShape(node, lower, upper)
      requires AboveLower(score, lower) && BelowUpper(score, upper)
      modifies TreeFootprint(node, lower, upper)
      ensures TreeShape(result, lower, upper)
      ensures result in old(TreeFootprint(node, lower, upper)) || fresh(result)
      ensures (forall obj :: obj in result.created ==> fresh(obj))
      ensures result.owned == old(TreeFootprint(node, lower, upper)) - result.retired + result.created
      ensures result.retired <= old(TreeFootprint(node, lower, upper))
      decreases Size(node)
    {
      if node == null {
        result := new DocNode(score, id, priority);
        result.created := {result, result.ids};
        result.retired := {};
      } else {
        result := node;
        if score == node.score {
          node.InsertId(id);
          result.created := node.created;
          result.retired := node.retired;
        } else if score < node.score {
          assert node !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert node.ids !in TreeFootprint(node.left, lower, Bounded(node.score));
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldLeftOwned && node.ids !in oldLeftOwned;
          var insertedLeft := this.InsertAt(node.left, score, id, priority, lower, Bounded(node.score));
          ghost var childCreated := insertedLeft.created;
          ghost var childRetired := insertedLeft.retired;
          assert insertedLeft.owned == oldLeftOwned + childCreated;
          assert forall obj :: obj in oldRightOwned ==> !fresh(obj);
          assert childCreated * oldRightOwned == {};
          assert insertedLeft.owned * oldRightOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.right == old(node.right);
          assert node.owned == old(node.owned);
          assert TreeShape(insertedLeft, lower, Bounded(node.score));
          node.left := insertedLeft;
          node.owned := {node, node.ids} + Owned(node.left) + Owned(node.right);
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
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
          if node.left.priority > node.priority { result := this.RotateRight(node, lower, upper); }
          result.created := childCreated;
          result.retired := childRetired;
        } else {
          assert node !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert node.ids !in TreeFootprint(node.right, Bounded(node.score), upper);
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldRightOwned && node.ids !in oldRightOwned;
          var insertedRight := this.InsertAt(node.right, score, id, priority, Bounded(node.score), upper);
          ghost var childCreated := insertedRight.created;
          ghost var childRetired := insertedRight.retired;
          assert insertedRight.owned == oldRightOwned + childCreated;
          assert forall obj :: obj in oldLeftOwned ==> !fresh(obj);
          assert childCreated * oldLeftOwned == {};
          assert insertedRight.owned * oldLeftOwned == {};
          assert node !in childCreated && node.ids !in childCreated;
          assert node.score == old(node.score) && node.priority == old(node.priority);
          assert node.ids == old(node.ids) && node.left == old(node.left);
          assert node.owned == old(node.owned);
          assert TreeShape(insertedRight, Bounded(node.score), upper);
          node.right := insertedRight;
          node.owned := {node, node.ids} + Owned(node.left) + Owned(node.right);
          assert node in node.owned && node.ids in node.owned;
          assert Owned(node.left) <= node.owned && Owned(node.right) <= node.owned;
          assert node !in Owned(node.left) && node.ids !in Owned(node.left);
          assert node !in Owned(node.right) && node.ids !in Owned(node.right);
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
          if node.right.priority > node.priority { result := this.RotateLeft(node, lower, upper); }
          result.created := childCreated;
          result.retired := childRetired;
        }
        assert node.left != node && node.right != node;
        this.Pull(result);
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