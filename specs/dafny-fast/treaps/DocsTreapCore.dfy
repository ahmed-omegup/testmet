include "DocsTreapModelProofs.dfy"

module FastDocsTreapCore refines FastDocsTreapModelProofs {
  ghost function ViewOf(node: DocNode?): TreeView
    reads node
  {
    if node == null then EmptyView else node.view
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
    ghost var view: TreeView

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
      ensures this.view == ViewNode(score, priority, [id], 1, EmptyView, EmptyView)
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
      this.view := ViewNode(score, priority, [id], 1, EmptyView, EmptyView);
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
      ensures forall existing: int :: existing in this.ids[..this.count] <==>
        existing == id || existing in old(this.ids[..this.count])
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
      ensures forall existing: int :: existing in this.ids[..this.count] <==>
        existing != id && existing in old(this.ids[..this.count])
      ensures forall existing :: existing in old(this.ids[..this.count]) && existing != id ==> existing in this.ids[..this.count]
      ensures id in old(this.ids[..this.count]) ==> this.count + 1 == old(this.count)
      ensures id !in old(this.ids[..this.count]) ==> this.count == old(this.count)
      ensures this.ids == old(this.ids)
      ensures this.score == old(this.score) && this.priority == old(this.priority)
      ensures this.left == old(this.left) && this.right == old(this.right)
      ensures this.size == old(this.size) && this.view == old(this.view)
      ensures this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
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
        invariant this.score == old(this.score) && this.priority == old(this.priority)
        invariant this.left == old(this.left) && this.right == old(this.right)
        invariant this.size == old(this.size) && this.view == old(this.view)
        invariant this.owned == old(this.owned) && this.localOwned == old(this.localOwned)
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

    constructor()
      ensures this.root == null
      ensures this.Valid()
      ensures this.Footprint() == {}
      ensures ViewPairs(ViewOf(this.root)) == {}
    { this.root := null; }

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

    ghost function Footprint(): set<object>
      reads this, this.root
    {
      Owned(this.root)
    }

    ghost predicate Valid()
      reads this, this.root, if this.root == null then {} else this.root.owned + {this.root.ids}
    {
      this !in this.Footprint() &&
      GlobalInvariant(this.root) && GlobalSorted(this.root)
    }

    ghost predicate LocalOwnership(node: DocNode)
      reads node, node.owned + {node.ids}
    {
      node.count > 0 && node.count <= node.ids.Length && node.left != node && node.right != node &&
      node in node.localOwned && node.ids in node.localOwned &&
      node.localOwned <= node.owned &&
      (node.left == null || node.left in node.owned) &&
      (node.right == null || node.right in node.owned) &&
      (node.left == null || node.left.ids in node.owned) &&
      (node.right == null || node.right.ids in node.owned) &&
      Owned(node.left) <= node.owned && Owned(node.right) <= node.owned &&
      node.owned == node.localOwned + Owned(node.left) + Owned(node.right) &&
      node.localOwned * Owned(node.left) == {} &&
      node.localOwned * Owned(node.right) == {} &&
      node !in Owned(node.left) && node.ids !in Owned(node.left) &&
      node !in Owned(node.right) && node.ids !in Owned(node.right) &&
      Owned(node.left) * Owned(node.right) == {} &&
      node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
    }

    ghost predicate TreeStructure(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (LocalOwnership(node) && ViewShape(node.view, lower, upper) &&
       TreeStructure(node.left, lower, Bounded(node.score)) &&
       TreeStructure(node.right, Bounded(node.score), upper))
    }

    lemma OwnedSetMonotone(root: DocNode, child: DocNode, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(root, lower, upper)
      requires child == root.left || child == root.right
      ensures LocalOwnership(child)
    {
      reveal TreeStructure();
      reveal LocalOwnership();
      if root.left == child {
        assert TreeStructure(root.left, lower, Bounded(root.score));
        assert LocalOwnership(child);
      } else {
        assert root.right == child;
        assert TreeStructure(root.right, Bounded(root.score), upper);
        assert LocalOwnership(child);
      }
    }

    ghost predicate TreeSizes(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeStructure(node, lower, upper)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (ViewSize(node.view) == node.size &&
       TreeSizes(node.left, lower, Bounded(node.score)) &&
       TreeSizes(node.right, Bounded(node.score), upper))
    }

    ghost predicate TreeShape(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      TreeStructure(node, lower, upper) && TreeSizes(node, lower, upper)
    }

    ghost predicate TreeHeap(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      node == null || ViewHeap(node.view)
    }

    ghost predicate GlobalStructure(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (LocalOwnership(node) &&
       node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right)) &&
       ViewBST(node.view) &&
       GlobalStructure(node.left) && GlobalStructure(node.right))
    }

    ghost predicate GlobalSizes(node: DocNode?)
      requires GlobalStructure(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null ||
      (ViewSize(node.view) == node.size &&
       GlobalSizes(node.left) && GlobalSizes(node.right))
    }

    ghost predicate GlobalHeap(node: DocNode?)
      requires GlobalStructure(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Owned(node)
    {
      node == null || (ViewHeap(node.view) && GlobalHeap(node.left) && GlobalHeap(node.right))
    }

    ghost predicate GlobalInvariant(node: DocNode?)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      GlobalStructure(node) && GlobalSizes(node) && GlobalHeap(node)
    }

    ghost function GlobalFootprint(node: DocNode?): set<object>
      reads node
    {
      if node == null then {} else node.owned
    }

    lemma GlobalChildren(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalInvariant(node.left) && GlobalInvariant(node.right)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        assert GlobalInvariant(node.left);
        assert GlobalInvariant(node.right);
      }
    }

    lemma GlobalSizeView(node: DocNode?)
      requires GlobalInvariant(node)
      ensures ViewSize(ViewOf(node)) == Size(node)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        assert ViewSize(ViewOf(node)) == Size(node);
      }
    }

    lemma GlobalSizeDecomposition(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> node.size == node.count + Size(node.left) + Size(node.right)
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal LocalOwnership();
        reveal ViewSize();
        assert node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        assert node.size == |node.ids[..node.count]| + ViewSize(ViewOf(node.left)) + ViewSize(ViewOf(node.right));
        assert |node.ids[..node.count]| == node.count;
        GlobalSizeView(node.left);
        GlobalSizeView(node.right);
      }
    }

    lemma GlobalChildrenDisjoint(node: DocNode?)
      requires GlobalInvariant(node)
      ensures node != null ==> GlobalFootprint(node.left) * GlobalFootprint(node.right) == {}
    {
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal LocalOwnership();
        assert GlobalFootprint(node.left) * GlobalFootprint(node.right) == {};
      }
    }

    ghost predicate GlobalSorted(node: DocNode?)
      requires GlobalInvariant(node)
      reads node, if node == null then {} else node.owned + {node.ids}
      decreases Size(node)
    {
      node == null || (node.SortedIds() && GlobalSorted(node.left) && GlobalSorted(node.right))
    }

    lemma GlobalSortedChildren(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures node != null ==> GlobalSorted(node.left) && GlobalSorted(node.right)
    {
      if node != null {
        reveal GlobalSorted();
      }
    }

    lemma GlobalViewBucketsSorted(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures ViewBucketsSorted(ViewOf(node))
      decreases Size(node)
    {
      if node != null {
        GlobalChildren(node);
        GlobalSortedChildren(node);
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal LocalOwnership();
        reveal node.SortedIds();
        assert node.view ==
          ViewNode(node.score, node.priority, node.ids[..node.count], node.size,
            ViewOf(node.left), ViewOf(node.right));
        assert ViewIdsSorted(node.ids[..node.count]) by {
          forall left, right | 0 <= left < right < |node.ids[..node.count]|
            ensures node.ids[..node.count][left] < node.ids[..node.count][right]
          {
            assert 0 <= left < right < node.count;
          }
        }
        GlobalViewBucketsSorted(node.left);
        GlobalViewBucketsSorted(node.right);
        reveal ViewBucketsSorted();
      }
    }

    lemma GlobalViewEntriesSorted(node: DocNode?)
      requires GlobalInvariant(node) && GlobalSorted(node)
      ensures ViewBST(ViewOf(node))
      ensures ViewBucketsSorted(ViewOf(node))
      ensures EntriesSorted(ViewEntries(ViewOf(node)))
      decreases Size(node)
    {
      GlobalViewBucketsSorted(node);
      if node != null {
        reveal GlobalInvariant();
        reveal GlobalStructure();
        assert ViewBST(ViewOf(node));
      }
      ViewEntriesSorted(ViewOf(node));
    }

    lemma TreeToGlobal(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
      ensures GlobalInvariant(node) && GlobalSorted(node)
      decreases Owned(node)
    {
      if node != null {
        TreeShapeChildren(node, lower, upper);
        reveal TreeHeap();
        reveal ViewHeap();
        TreeToGlobal(node.left, lower, Bounded(node.score));
        TreeToGlobal(node.right, Bounded(node.score), upper);
        ViewShapeImpliesBST(node.view, lower, upper);
        reveal TreeStructure();
        reveal TreeSizes();
        reveal ViewShape();
        reveal LocalOwnership();
        reveal GlobalInvariant();
        reveal GlobalStructure();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal GlobalSorted();
      }
    }

    lemma GlobalToTree(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires GlobalInvariant(node) && GlobalSorted(node)
      requires lower.Bounded? ==> ViewAllGreater(ViewOf(node), lower.score)
      requires upper.Bounded? ==> ViewAllLess(ViewOf(node), upper.score)
      ensures TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
      decreases Owned(node)
    {
      if node != null {
        GlobalChildren(node);
        GlobalSortedChildren(node);
        reveal GlobalStructure();
        reveal LocalOwnership();
        ViewBSTNodeChildren(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
        if lower.Bounded? { ViewAllGreaterChildren(node.view, lower.score); }
        if upper.Bounded? { ViewAllLessChildren(node.view, upper.score); }
        GlobalToTree(node.left, lower, Bounded(node.score));
        GlobalToTree(node.right, Bounded(node.score), upper);
        reveal TreeStructure();
        reveal TreeSizes();
        reveal TreeShape();
        reveal TreeHeap();
        reveal GlobalInvariant();
        reveal GlobalSizes();
        reveal GlobalHeap();
        reveal GlobalSorted();
        reveal ViewShape();
        reveal ViewIdsSorted();
        reveal ViewAllGreater();
        reveal ViewAllLess();
      }
    }

    ghost predicate TreeInvariant(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      reads node, if node == null then {} else node.owned + {node.ids}
    {
      TreeShape(node, lower, upper) && TreeHeap(node, lower, upper)
    }

    lemma TreeShapeChildren(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit)
      requires TreeShape(node, lower, upper)
      ensures node != null ==>
        TreeShape(node.left, lower, Bounded(node.score)) &&
        TreeShape(node.right, Bounded(node.score), upper)
    {
      if node != null {
        reveal TreeShape();
        reveal TreeStructure();
        reveal LocalOwnership();
        reveal ViewShape();
        assert ViewShape(node.view, lower, upper);
        if node.left != null {
          OwnedSetMonotone(node, node.left, lower, upper);
          assert ViewShape(node.left.view, lower, Bounded(node.score));
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeSizes(node.left, lower, Bounded(node.score));
        }
        if node.right != null {
          OwnedSetMonotone(node, node.right, lower, upper);
          assert ViewShape(node.right.view, Bounded(node.score), upper);
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeSizes(node.right, Bounded(node.score), upper);
        }
      }
    }

    ghost function TreeFootprint(node: DocNode?, lower: ScoreLimit, upper: ScoreLimit): set<object>
      reads node
    {
      if node == null then
        {}
      else
        node.owned
    }

    method Pull(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      modifies node
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
      ensures old(node.left != node && node.right != node &&
        ViewSize(ViewOf(node.left)) == Size(node.left) && ViewSize(ViewOf(node.right)) == Size(node.right)) ==>
        node.size == ViewSize(node.view)
    {
      node.size := node.count + Size(node.left) + Size(node.right);
      node.view := ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right));
    }

    method PullSynced(node: DocNode)
      requires node.left != node && node.right != node
      requires node.count <= node.ids.Length
      requires ViewSize(ViewOf(node.left)) == Size(node.left)
      requires ViewSize(ViewOf(node.right)) == Size(node.right)
      modifies node
      ensures node.count <= node.ids.Length
      ensures node.score == old(node.score) && node.priority == old(node.priority)
      ensures node.ids == old(node.ids) && node.count == old(node.count)
      ensures node.left == old(node.left) && node.right == old(node.right)
      ensures ViewOf(node.left) == old(ViewOf(node.left)) && ViewOf(node.right) == old(ViewOf(node.right))
      ensures node.owned == old(node.owned) && node.localOwned == old(node.localOwned) && node.created == old(node.created)
      ensures node.size == ViewSize(node.view)
      ensures node.view == ViewNode(node.score, node.priority, node.ids[..node.count], node.size, ViewOf(node.left), ViewOf(node.right))
    {
      this.Pull(node);
      reveal ViewSize();
      assert node.size == ViewSize(node.view);
    }

    method RotateRight(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.left != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.left.right))
      requires node.left.priority >= node.priority
      requires node.left.right == null || node.left.right.priority <= node.priority
      requires node.right == null || node.right.priority <= node.priority
      requires node.left != node && node.left.right != node && node.right != node
      requires node.left.left != node.left
      requires node.left.right != node.left && node.right != node.left
      modifies node, node.left
      ensures root == old(node.left)
      ensures node.priority == old(node.priority)
      ensures root.left == old(node.left.left)
      ensures root.right == node
      ensures node.left == old(node.left.right)
      ensures node.right == old(node.right)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      ensures ViewPairs(root.view) == old(ViewPairs(node.view))
    {
      var pivot: DocNode := node.left;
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

    method {:isolate_assertions} RotateLeft(node: DocNode, lower: ScoreLimit, upper: ScoreLimit) returns (root: DocNode)
      requires TreeStructure(node, lower, upper)
      requires node.right != null
      requires TreeShape(node.left, lower, Bounded(node.score))
      requires TreeShape(node.right, Bounded(node.score), upper)
      requires TreeSizes(node.left, lower, Bounded(node.score))
      requires TreeSizes(node.right, Bounded(node.score), upper)
      requires ViewHeap(ViewOf(node.left))
      requires ViewHeap(ViewOf(node.right))
      requires ViewHeap(ViewOf(node.right.left))
      requires node.right.priority >= node.priority
      requires node.right.left == null || node.right.left.priority <= node.priority
      requires node.left == null || node.left.priority <= node.priority
      requires node.right != node && node.right.left != node && node.left != node
      requires node.right.right != node.right
      requires node.right.left != node.right && node.left != node.right
      modifies node, node.right
      ensures root == old(node.right)
      ensures node.priority == old(node.priority)
      ensures root.right == old(node.right.right)
      ensures root.left == node
      ensures node.right == old(node.right.left)
      ensures node.left == old(node.left)
      ensures node.size == node.count + Size(node.left) + Size(node.right)
      ensures root.size == root.count + Size(root.left) + Size(root.right)
      ensures TreeShape(root, lower, upper)
      ensures ViewHeap(root.view)
      ensures root.owned == old(node.owned)
      ensures ViewPairs(root.view) == old(ViewPairs(node.view))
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

  }
}
