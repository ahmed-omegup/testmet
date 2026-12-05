include "DocsTreapCore.dfy"

module FastDocsTreapInsert refines FastDocsTreapCore {
  class DocsTreap ... {
    method {:isolate_assertions} InsertAt(node: DocNode?, score: int, id: int, priority: int, lower: ScoreLimit, upper: ScoreLimit) returns (result: DocNode)
      requires TreeShape(node, lower, upper)
      requires TreeHeap(node, lower, upper)
      requires AboveLower(score, lower) && BelowUpper(score, upper)
      modifies TreeFootprint(node, lower, upper)
      ensures TreeShape(result, lower, upper)
      ensures TreeHeap(result, lower, upper)
      ensures (forall obj :: obj in result.created ==> fresh(obj))
      ensures result.owned == old(TreeFootprint(node, lower, upper)) + result.created
      ensures ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)}
      ensures node == null ==> result.left == null && result.right == null
      ensures node != null && result.priority > old(node.priority) ==>
        (result.left == null || result.left.priority <= old(node.priority)) &&
        (result.right == null || result.right.priority <= old(node.priority))
      decreases Size(node)
    {
      ghost var initialFootprint := TreeFootprint(node, lower, upper);
      if node == null {
        result := new DocNode(score, id, priority);
        result.created := {result, result.ids};
        assert result.score == score;
        assert AboveLower(result.score, lower) && BelowUpper(result.score, upper);
        assert result.left == null && result.right == null;
        reveal LocalOwnership();
        reveal ViewShape();
        reveal ViewIdsSorted();
        reveal ViewSize();
        assert LocalOwnership(result);
        match result.view
          case EmptyView => assert false;
          case ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView) =>
            assert viewScore == result.score;
            assert viewIds == [id];
            assert viewSize == 1;
            assert leftView == EmptyView && rightView == EmptyView;
            assert ViewIdsSorted(viewIds);
            assert viewSize == |viewIds| + ViewSize(leftView) + ViewSize(rightView);
            assert AboveLower(viewScore, lower);
            assert BelowUpper(viewScore, upper);
            assert ViewShape(EmptyView, lower, Bounded(viewScore));
            assert ViewShape(EmptyView, Bounded(viewScore), upper);
            assert ViewShape(ViewNode(viewScore, viewPriority, viewIds, viewSize, leftView, rightView), lower, upper);
            reveal ViewHeap();
            assert ViewHeap(result.view);
        assert ViewShape(result.view, lower, upper);
        assert result.count == 1;
        assert result.size == 1;
        assert Size(result.left) == 0 && Size(result.right) == 0;
        reveal TreeStructure();
        reveal TreeSizes();
        assert TreeStructure(result, lower, upper);
        assert result.size == result.count + Size(result.left) + Size(result.right);
        assert TreeSizes(result.left, lower, Bounded(result.score));
        assert TreeSizes(result.right, Bounded(result.score), upper);
        assert result.left == null && result.right == null;
        assert TreeSizes(result, lower, upper);
        assert TreeShape(result, lower, upper);
        assert TreeShape(result.left, lower, Bounded(result.score));
        assert TreeShape(result.right, Bounded(result.score), upper);
        assert result.owned == result.created;
        assert ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)};
      } else {
        result := node;
        if score == node.score {
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
          var oldRightNode := node.right;
          TreeShapeChildren(node, lower, upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          node.InsertId(id);
          result.created := node.created;
          assert node.localOwned == oldLocalOwned + result.created;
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
          assert node.left != node && node.right != node;
          this.Pull(node);
          assert TreeStructure(oldLeftNode, lower, Bounded(node.score));
          assert TreeStructure(oldRightNode, Bounded(node.score), upper);
          assert TreeShape(oldLeftNode, lower, Bounded(node.score));
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.right != node;
          assert node.left == oldLeftNode && node.right == oldRightNode;
          if oldLeftNode != null { assert ViewHeap(oldLeftNode.view); }
          if oldRightNode != null { assert ViewHeap(oldRightNode.view); }
          reveal ViewHeap();
          assert ViewHeap(node.view);
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == oldNodeOwned + result.created;
          assert ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)};
        } else if score < node.score {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert node.ids !in TreeFootprint(node.left, lower, Bounded(node.score));
          assert TreeShape(node.right, Bounded(node.score), upper);
          var oldRightNode := node.right;
          ghost var oldNodeOwned := node.owned;
          ghost var oldLeftFootprint := TreeFootprint(node.left, lower, Bounded(node.score));
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldLeftNode := node.left;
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
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedLeft := this.InsertAt(oldLeftNode, score, id, priority, lower, Bounded(node.score));
          ghost var childCreated := insertedLeft.created;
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
          reveal ViewHeap();
          assert ViewHeap(insertedLeft.view);
          assert node.right == oldRightNode;
          assert Owned(oldRightNode) == oldRightOwned;
          assert TreeShape(oldRightNode, Bounded(node.score), upper);
          if oldRightNode != null { reveal ViewHeap(); assert ViewHeap(oldRightNode.view); }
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
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.left != node;
          assert node.left.right != node;
          assert node.right != node;
          assert node.left.left != node.left;
          assert node.left.right != node.left;
          assert node.right != node.left;
          reveal ViewHeap();
          if node.left != null { assert ViewHeap(node.left.view); }
          if node.right != null { assert ViewHeap(node.right.view); }
          if node.left.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(node.left.view);
            if node.left.right != null { assert ViewHeap(node.left.right.view); }
            assert node.right == null || ViewHeap(node.right.view);
            result := this.RotateRight(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          assert result.priority > old(node.priority) ==>
            (result.left == null || result.left.priority <= old(node.priority)) &&
            (result.right == null || result.right.priority <= old(node.priority));
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
          assert ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)};
        } else {
          TreeShapeChildren(node, lower, upper);
          assert node !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert node.ids !in TreeFootprint(node.right, Bounded(node.score), upper);
          assert TreeShape(node.left, lower, Bounded(node.score));
          var oldLeftNode := node.left;
          ghost var oldNodeOwned := node.owned;
          ghost var oldRightFootprint := TreeFootprint(node.right, Bounded(node.score), upper);
          ghost var oldLocalOwned := node.localOwned;
          ghost var oldLeftOwned := Owned(node.left);
          ghost var oldRightOwned := Owned(node.right);
          var oldRightNode := node.right;
          assert oldLeftOwned * oldRightOwned == {};
          assert node !in oldRightOwned && node.ids !in oldRightOwned;
          assert oldNodeOwned == oldLocalOwned + oldLeftOwned + oldRightOwned;
          TreeShapeChildren(node, lower, upper);
          var insertedRight := this.InsertAt(oldRightNode, score, id, priority, Bounded(node.score), upper);
          ghost var childCreated := insertedRight.created;
            assert insertedRight.owned == oldRightFootprint + childCreated;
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
          reveal ViewHeap();
          assert ViewHeap(insertedRight.view);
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
          assert node.left != node && node.right != node;
          this.Pull(node);
          reveal ViewHeap();
          assert TreeStructure(node.left, lower, Bounded(node.score));
          assert TreeStructure(node.right, Bounded(node.score), upper);
          assert TreeStructure(node, lower, upper);
          assert node.right != node;
          assert node.right.left != node;
          assert node.left != node;
          assert node.right.right != node.right;
          assert node.right.left != node.right;
          assert node.left != node.right;
          reveal ViewHeap();
          if node.left != null { assert ViewHeap(node.left.view); }
          if node.right != null { assert ViewHeap(node.right.view); }
          if node.right.priority > node.priority {
            reveal ViewHeap();
            assert ViewHeap(ViewOf(node.left));
            assert ViewHeap(ViewOf(node.right));
            assert ViewHeap(ViewOf(node.right.left));
            result := this.RotateLeft(node, lower, upper);
          } else {
            assert ViewHeap(node.view);
          }
          assert result.priority > old(node.priority) ==>
            (result.left == null || result.left.priority <= old(node.priority)) &&
            (result.right == null || result.right.priority <= old(node.priority));
          result.created := childCreated;
          reveal ViewHeap();
          assert ViewHeap(result.view);
          assert TreeShape(result, lower, upper);
          assert result.owned == initialFootprint + result.created;
          assert ViewPairs(ViewOf(result)) == old(ViewPairs(ViewOf(node))) + {(score, id)};
        }
      }
    }

    method {:isolate_assertions} Add(score: int, id: int)
      requires this.Valid()
      modifies this, this.Footprint()
      ensures this.Valid()
      ensures ViewPairs(ViewOf(this.root)) == old(ViewPairs(ViewOf(this.root))) + {(score, id)}
      ensures forall obj :: obj in this.Footprint() - old(this.Footprint()) ==> fresh(obj)
      ensures fresh(this.Footprint() - old(this.Footprint()))
    {
      GlobalToTree(this.root, Unbounded, Unbounded);
      var priority := ((score + 1) * 1103515245 + (id + 1) * 12345) % 2147483647;
      this.root := this.InsertAt(this.root, score, id, priority, Unbounded, Unbounded);
      TreeToGlobal(this.root, Unbounded, Unbounded);
    }

  }
}
