use vstd::prelude::*;

verus! {

pub open spec fn sorted_ids(ids: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ids.len() ==> ids[i] < ids[j]
}

pub fn docs_lower_bound(ids: &Vec<i64>, id: i64) -> (position: usize)
    requires sorted_ids(ids@)
    ensures
        position <= ids@.len(),
        forall|i: int| 0 <= i < position ==> ids@[i] < id,
        forall|i: int| position <= i < ids@.len() ==> id <= ids@[i],
{
    let mut low: usize = 0;
    let mut high: usize = ids.len();
    while low < high
        invariant
            sorted_ids(ids@),
            0 <= low <= high <= ids@.len(),
            forall|i: int| 0 <= i < low ==> ids@[i] < id,
            forall|i: int| high <= i < ids@.len() ==> id <= ids@[i],
        decreases high - low,
    {
        let mid = low + (high - low) / 2;
        if ids[mid] < id {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

pub fn docs_insert_id(ids: &mut Vec<i64>, id: i64)
    requires sorted_ids(old(ids)@), old(ids)@.len() < usize::MAX
    ensures
        sorted_ids(final(ids)@),
        if old(ids)@.contains(id) {
            final(ids)@ == old(ids)@
        } else {
            exists|p: int| 0 <= p <= old(ids)@.len()
                && (forall|i: int| 0 <= i < p ==> old(ids)@[i] < id)
                && (forall|i: int| p <= i < old(ids)@.len() ==> id <= old(ids)@[i])
                && final(ids)@ == old(ids)@.insert(p, id)
        },
{
    let pos = docs_lower_bound(ids, id);
    if pos < ids.len() && ids[pos] == id {
        return;
    }
    ids.insert(pos, id);
}

pub fn docs_remove_id(ids: &mut Vec<i64>, id: i64)
    requires sorted_ids(old(ids)@)
    ensures
        sorted_ids(final(ids)@),
        if old(ids)@.contains(id) {
            exists|p: int| 0 <= p < old(ids)@.len()
                && old(ids)@[p] == id && final(ids)@ == old(ids)@.remove(p)
        } else {
            final(ids)@ == old(ids)@
        },
{
    let pos = docs_lower_bound(ids, id);
    if pos < ids.len() && ids[pos] == id {
        ids.remove(pos);
    }
}

pub struct QueryEntry {
    pub id: i64,
    pub base_score: i64,
    pub max_cap: i64,
}

pub fn query_remove_first(items: &mut Vec<QueryEntry>, id: i64)
    ensures
        if exists|i: int| 0 <= i < old(items)@.len() && old(items)@[i].id == id {
            exists|p: int| 0 <= p < old(items)@.len()
                && old(items)@[p].id == id
                && (forall|i: int| 0 <= i < p ==> old(items)@[i].id != id)
                && final(items)@ == old(items)@.remove(p)
        } else {
            final(items)@ == old(items)@
        },
{
    let mut pos: usize = 0;
    while pos < items.len() && items[pos].id != id
        invariant
            0 <= pos <= items@.len(),
            items@ == old(items)@,
            forall|i: int| 0 <= i < pos ==> items@[i].id != id,
        decreases items@.len() - pos,
    {
        pos += 1;
    }
    if pos < items.len() {
        items.remove(pos);
    }
}

pub fn query_insert(items: &mut Vec<QueryEntry>, entry: QueryEntry)
    requires old(items)@.len() < usize::MAX
    ensures final(items)@ == old(items)@.push(entry),
{
    items.push(entry);
}

pub fn query_bucket_maxima(items: &Vec<QueryEntry>) -> (result: Option<(i64, i64)>)
    ensures
        items@.len() == 0 ==> result.is_none(),
        items@.len() > 0 ==> result.is_some(),
        result.is_some() ==> {
            let (score, cap) = result.unwrap();
            (forall|i: int| 0 <= i < items@.len() ==>
                items@[i].base_score <= score && items@[i].max_cap <= cap)
            && (exists|i: int| 0 <= i < items@.len() && items@[i].base_score == score)
            && (exists|i: int| 0 <= i < items@.len() && items@[i].max_cap == cap)
        },
{
    if items.len() == 0 {
        return None;
    }
    let mut score = items[0].base_score;
    let mut cap = items[0].max_cap;
    let mut i: usize = 1;
    while i < items.len()
        invariant
            1 <= i <= items@.len(),
            forall|j: int| 0 <= j < i ==>
                items@[j].base_score <= score && items@[j].max_cap <= cap,
            exists|j: int| 0 <= j < i && items@[j].base_score == score,
            exists|j: int| 0 <= j < i && items@[j].max_cap == cap,
        decreases items@.len() - i,
    {
        if items[i].base_score > score {
            score = items[i].base_score;
        }
        if items[i].max_cap > cap {
            cap = items[i].max_cap;
        }
        i += 1;
    }
    Some((score, cap))
}

pub open spec fn bucket_match_ids(
    items: Seq<QueryEntry>, value: i64, cutoff: i64, accumulated: i64,
) -> Seq<i64>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        let last = items.last();
        bucket_match_ids(items.drop_last(), value, cutoff, accumulated)
            + if last.max_cap >= value && (last.base_score as int) + (accumulated as int) > cutoff {
                seq![last.id]
            } else {
                Seq::empty()
            }
    }
}

pub fn query_bucket_matches(
    items: &Vec<QueryEntry>, value: i64, cutoff: i64, accumulated: i64,
) -> (ids: Vec<i64>)
    ensures ids@ == bucket_match_ids(items@, value, cutoff, accumulated),
{
    let mut ids: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < items.len()
        invariant
            i <= items@.len(),
            ids@.len() <= i,
            ids@ == bucket_match_ids(items@.take(i as int), value, cutoff, accumulated),
        decreases items@.len() - i,
    {
        let entry = &items[i];
        if entry.max_cap >= value && (entry.base_score as i128) + (accumulated as i128) > (cutoff as i128) {
            ids.push(entry.id);
        }
        proof {
            assert(items@.take((i + 1) as int).drop_last() == items@.take(i as int));
            assert(items@.take((i + 1) as int).last() == items@[i as int]);
        }
        i += 1;
    }
    assert(items@.take(i as int) == items@);
    ids
}

pub fn query_cache_prunes(
    subtree_cap: i64, subtree_max: i64, accumulated: i64, value: i64, cutoff: i64,
) -> (prunes: bool)
    ensures
        prunes == (subtree_cap < value
            || (subtree_max as int) + (accumulated as int) <= cutoff),
{
    subtree_cap < value || (subtree_max as i128) + (accumulated as i128) <= (cutoff as i128)
}

pub proof fn query_cache_pruning_sound(
    subtree_cap: i64, subtree_max: i64, accumulated: i64, value: i64, cutoff: i64,
    subtree_relative_score: i64, cap: i64,
)
    requires
        subtree_relative_score <= subtree_max,
        cap <= subtree_cap,
        subtree_cap < value || (subtree_max as int) + (accumulated as int) <= cutoff,
    ensures cap < value || (subtree_relative_score as int) + (accumulated as int) <= cutoff,
{
}

const MODULUS: i128 = 2_147_483_647;

fn priority_mod(n: i128) -> (result: i128)
    requires n > i128::MIN
    ensures result as int == (n as int) % 2147483647,
{
    if n >= 0 {
        n % MODULUS
    } else {
        let r = (-n) % MODULUS;
        proof {
            vstd::arithmetic::div_mod::lemma_mod_adds(n as int, -(n as int), MODULUS as int);
        }
        if r == 0 { 0 } else { MODULUS - r }
    }
}

pub fn docs_priority(score: i64, id: i64) -> (priority: i128)
    ensures priority as int ==
        (((score as int) + 1) * 1103515245 + ((id as int) + 1) * 12345) % 2147483647,
{
    let n = ((score as i128) + 1) * 1103515245 + ((id as i128) + 1) * 12345;
    priority_mod(n)
}

pub fn query_priority(key: i64) -> (priority: i128)
    ensures priority as int == (((key as int) + 1) * 1103515245 + 12345) % 2147483647,
{
    let n = ((key as i128) + 1) * 1103515245 + 12345;
    priority_mod(n)
}

} // verus!
