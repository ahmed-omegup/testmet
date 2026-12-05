module FastQueryNodes {
  ghost function MaxInt(a: int, b: int): int {
    if a >= b then a else b
  }

  class QueryEntry {
    const id: int
    const baseScore: int
    const maxCap: int

    constructor(id: int, baseScore: int, maxCap: int)
      ensures this.id == id && this.baseScore == baseScore && this.maxCap == maxCap
    {
      this.id, this.baseScore, this.maxCap := id, baseScore, maxCap;
    }
  }

  class QueryNode {
    const key: int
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

    ghost function ExpectedMax(): int
      reads this, this.left, this.right
    {
      MaxInt(
        if this.left == null then this.localMax + this.localAdd
        else MaxInt(this.localMax + this.localAdd, this.left.subtreeMax),
        if this.right == null then this.localMax + this.localAdd else this.right.subtreeMax)
        + this.add
    }

    ghost function ExpectedCap(): int
      reads this, this.left, this.right
    {
      MaxInt(
        if this.left == null then this.localCap else MaxInt(this.localCap, this.left.subtreeCap),
        if this.right == null then this.localCap else this.right.subtreeCap)
    }

    ghost predicate CacheValid()
      reads this, this.left, this.right
    {
      this.subtreeMax == this.ExpectedMax() && this.subtreeCap == this.ExpectedCap()
    }

    ghost predicate BucketValid()
      reads this, this.items
    {
      0 < this.items.Length && this.count <= this.items.Length &&
      (forall i: nat :: i < this.count ==> this.items[i] != null) &&
      (this.count > 0 ==>
        (forall i: nat :: i < this.count ==>
          this.items[i].baseScore <= this.localMax && this.items[i].maxCap <= this.localCap) &&
        (exists i: nat :: i < this.count && this.items[i].baseScore == this.localMax) &&
        (exists i: nat :: i < this.count && this.items[i].maxCap == this.localCap))
    }

    lemma CacheBounds()
      requires this.BucketValid() && this.CacheValid()
      ensures forall i: nat :: i < this.count ==>
        this.items[i].baseScore + this.localAdd + this.add <= this.subtreeMax &&
        this.items[i].maxCap <= this.subtreeCap
      ensures this.left != null ==>
        this.left.subtreeMax + this.add <= this.subtreeMax &&
        this.left.subtreeCap <= this.subtreeCap
      ensures this.right != null ==>
        this.right.subtreeMax + this.add <= this.subtreeMax &&
        this.right.subtreeCap <= this.subtreeCap
    {
    }

    lemma CachePrunes(value: int, cutoff: int, accumulated: int)
      requires this.BucketValid() && this.CacheValid()
      requires this.subtreeCap < value || this.subtreeMax + accumulated <= cutoff
      ensures forall i: nat :: i < this.count ==>
        this.items[i].maxCap < value ||
          this.items[i].baseScore + this.localAdd + this.add + accumulated <= cutoff
      ensures this.left != null ==>
        this.left.subtreeCap < value || this.left.subtreeMax + this.add + accumulated <= cutoff
      ensures this.right != null ==>
        this.right.subtreeCap < value || this.right.subtreeMax + this.add + accumulated <= cutoff
    {
      this.CacheBounds();
    }

    constructor(key: int, id: int, baseScore: int, maxCap: int)
      ensures this.BucketValid()
      ensures this.CacheValid()
      ensures this.count == 1 && this.items[0] != null
      ensures this.items[0].id == id && this.items[0].baseScore == baseScore
      ensures this.items[0].maxCap == maxCap
      ensures fresh(this.items) && fresh(this.items[0])
      ensures this.left == null && this.right == null && this.add == 0 && this.localAdd == 0
      ensures this.localMax == baseScore && this.localCap == maxCap
      ensures this.subtreeMax == baseScore && this.subtreeCap == maxCap
      ensures this.key == key
      ensures this.priority == ((key + 1) * 1103515245 + 12345) % 2147483647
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
      ensures old(this.count) == old(this.items.Length) ==> fresh(this.items)
      ensures old(this.count) < old(this.items.Length) ==> this.items == old(this.items)
      ensures this.priority == old(this.priority)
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
      ensures this.priority == old(this.priority)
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

}
