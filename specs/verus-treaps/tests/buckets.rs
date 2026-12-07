use std::collections::BTreeSet;
use verus_treaps::{
    docs_insert_id, docs_lower_bound, docs_priority, docs_remove_id, query_bucket_matches,
    query_bucket_maxima, query_cache_prunes, query_insert, query_priority, query_remove_first,
    QueryEntry,
};

fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn docs_bucket_matches_ordered_set() {
    let mut ids = Vec::new();
    let mut expected = BTreeSet::new();
    let mut state = 0x1234_5678_9abc_def0;
    for _ in 0..10_000 {
        let value = (next(&mut state) % 101) as i64 - 50;
        if next(&mut state) & 1 == 0 {
            docs_insert_id(&mut ids, value);
            expected.insert(value);
        } else {
            docs_remove_id(&mut ids, value);
            expected.remove(&value);
        }
        assert_eq!(ids, expected.iter().copied().collect::<Vec<_>>());
        assert_eq!(docs_lower_bound(&ids, value), ids.partition_point(|x| *x < value));
    }
}

#[test]
fn query_duplicate_deletion_preserves_order() {
    let mut items = Vec::new();
    for (id, score, cap) in [(7, 10, 4), (8, -5, 6), (7, 20, 9)] {
        query_insert(&mut items, QueryEntry { id, base_score: score, max_cap: cap });
    }
    query_remove_first(&mut items, 7);
    assert_eq!(
        items.iter().map(|e| (e.id, e.base_score, e.max_cap)).collect::<Vec<_>>(),
        [(8, -5, 6), (7, 20, 9)]
    );
    query_remove_first(&mut items, 999);
    assert_eq!(items.len(), 2);
    query_remove_first(&mut items, 7);
    query_remove_first(&mut items, 8);
    query_remove_first(&mut items, 8);
    assert!(items.is_empty());
}

#[test]
fn query_maxima_and_filter_use_caps_and_strict_cutoff() {
    let mut items = Vec::new();
    assert_eq!(query_bucket_maxima(&items), None);
    for (id, score, cap) in [(1, 10, 8), (2, 11, 5), (1, -3, 10), (3, 12, 8)] {
        query_insert(&mut items, QueryEntry { id, base_score: score, max_cap: cap });
    }
    assert_eq!(query_bucket_maxima(&items), Some((12, 10)));
    assert_eq!(query_bucket_matches(&items, 8, 12, 2), [3]);
    assert_eq!(query_bucket_matches(&items, 8, -10, -2), [1, 1, 3]);
    assert!(query_bucket_matches(&items, 11, -100, 0).is_empty());
    query_remove_first(&mut items, 3);
    assert_eq!(query_bucket_maxima(&items), Some((11, 10)));
}

#[test]
fn priorities_match_dafny_modulo_at_signed_boundaries() {
    let values = [i64::MIN, i64::MIN + 1, -2, -1, 0, 1, i64::MAX - 1, i64::MAX];
    let modulus = 2_147_483_647_i128;
    for key in values {
        let expected = ((key as i128 + 1) * 1_103_515_245 + 12_345).rem_euclid(modulus);
        assert_eq!(query_priority(key), expected);
        for id in values {
            let expected = ((key as i128 + 1) * 1_103_515_245
                + (id as i128 + 1) * 12_345)
                .rem_euclid(modulus);
            assert_eq!(docs_priority(key, id), expected);
        }
    }
}

#[test]
fn query_filter_addition_does_not_overflow_i64() {
    let items = vec![
        QueryEntry { id: 1, base_score: i64::MAX, max_cap: 10 },
        QueryEntry { id: 2, base_score: i64::MIN, max_cap: 10 },
    ];
    assert_eq!(query_bucket_matches(&items, 0, i64::MAX, i64::MAX), [1]);
    assert_eq!(query_bucket_matches(&items, 0, i64::MIN, i64::MIN), [1]);
}

#[test]
fn cache_pruning_uses_cap_or_maximum_and_strict_score() {
    assert!(query_cache_prunes(9, i64::MAX, 1, 10, i64::MIN));
    assert!(query_cache_prunes(10, 5, 2, 10, 7));
    assert!(!query_cache_prunes(10, 5, 2, 10, 6));
    assert!(!query_cache_prunes(10, i64::MAX, i64::MAX, 10, i64::MAX));
}

#[test]
fn query_bucket_differential() {
    let mut items = Vec::new();
    let mut expected = Vec::<(i64, i64, i64)>::new();
    let mut state = 0xfeed_beef_1234_5678;
    for _ in 0..2_000 {
        let id = (next(&mut state) % 17) as i64 - 8;
        if next(&mut state) & 1 == 0 {
            let score = (next(&mut state) % 41) as i64 - 20;
            let cap = (next(&mut state) % 41) as i64 - 20;
            query_insert(&mut items, QueryEntry { id, base_score: score, max_cap: cap });
            expected.push((id, score, cap));
        } else {
            query_remove_first(&mut items, id);
            if let Some(position) = expected.iter().position(|entry| entry.0 == id) {
                expected.remove(position);
            }
        }
        let value = (next(&mut state) % 41) as i64 - 20;
        let cutoff = (next(&mut state) % 41) as i64 - 20;
        let accumulated = (next(&mut state) % 41) as i64 - 20;
        let matching = expected.iter()
            .filter(|&&(_, score, cap)| cap >= value && score + accumulated > cutoff)
            .map(|entry| entry.0)
            .collect::<Vec<_>>();
        assert_eq!(query_bucket_matches(&items, value, cutoff, accumulated), matching);
        assert_eq!(
            query_bucket_maxima(&items),
            expected.iter().map(|entry| entry.1).max()
                .zip(expected.iter().map(|entry| entry.2).max())
        );
    }
}
