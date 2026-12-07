use crate::btree_index::RangeQueryIndex;
use crate::connection_registry::{ConnectionRegistry, Notification, DocState};
use crate::doc_index::DocIndex;
use crate::retrieval_job::RetrievalJobIndex;
use crate::storage::SubscriptionStore;
use std::collections::{HashMap, HashSet};
use prost::Message;
use std::sync::Arc;
use tokio::sync::RwLock;
use tokio_postgres::{Client, NoTls};
use tracing::{error, info};

type ReplicationResult = Result<(), Box<dyn std::error::Error + Send + Sync>>;

mod decoderbufs {
    include!(concat!(env!("OUT_DIR"), "/decoderbufs.rs"));
}

/// Start PostgreSQL logical replication reader
pub async fn start_replication(
    pg_url: String,
    range_index: Arc<RwLock<RangeQueryIndex>>,
    storage: Arc<SubscriptionStore>,
    registry: Arc<ConnectionRegistry>,
    retrieval_jobs: Arc<RetrievalJobIndex>,
    doc_index: Arc<RwLock<DocIndex>>,
) {
    if let Err(e) = run_replication(&pg_url, range_index, storage, registry, retrieval_jobs, doc_index).await {
        error!("Fatal replication error: {}", e);
        std::process::exit(1);
    }
}

async fn run_replication(
    pg_url: &str,
    range_index: Arc<RwLock<RangeQueryIndex>>,
    storage: Arc<SubscriptionStore>,
    registry: Arc<ConnectionRegistry>,
    retrieval_jobs: Arc<RetrievalJobIndex>,
    doc_index: Arc<RwLock<DocIndex>>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let (client, connection) = tokio_postgres::connect(pg_url, NoTls).await?;
    tokio::spawn(async move {
        if let Err(e) = connection.await {
            error!("PostgreSQL connection error: {}", e);
        }
    });

    info!("Connected to PostgreSQL for replication");
    setup_replication_slot(&client).await?;
    consume_changes(client, range_index, storage, registry, retrieval_jobs, doc_index).await?;
    Ok(())
}

async fn setup_replication_slot(client: &Client) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let rows = client
        .query(
            "SELECT * FROM pg_replication_slots WHERE slot_name = 'btree_pubsub_slot'",
            &[],
        )
        .await?;
    if rows.is_empty() {
        info!("Creating replication slot...");
        client
            .simple_query("SELECT pg_create_logical_replication_slot('btree_pubsub_slot', 'decoderbufs')")
            .await?;
        info!("Replication slot created");
    } else {
        info!("Replication slot already exists");
    }
    Ok(())
}

async fn consume_changes(
    client: Client,
    range_index: Arc<RwLock<RangeQueryIndex>>,
    storage: Arc<SubscriptionStore>,
    registry: Arc<ConnectionRegistry>,
    retrieval_jobs: Arc<RetrievalJobIndex>,
    doc_index: Arc<RwLock<DocIndex>>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    info!("Starting to consume logical replication stream...");
    let query = "SELECT lsn, xid, data FROM pg_logical_slot_get_binary_changes('btree_pubsub_slot', NULL, NULL)";
    let mut transactions = ReplicationTransactions::default();
    loop {
        match client.query(query, &[]).await {
            Ok(rows) => {
                if rows.len() > 0 { info!("Received {} replication messages", rows.len()); }
                for row in rows {
                    let data: Vec<u8> = row.try_get(2)?;
                    if let Some(changes) = transactions.push(&data)? {
                        for change in changes {
                            process_decoderbufs_message(
                                &change,
                                &range_index,
                                &storage,
                                &registry,
                                &retrieval_jobs,
                                &doc_index,
                            )
                            .await?;
                        }
                    }
                }
                // Preserve polling-cycle retrieval rotation after committed changes are applied.
                retrieval_jobs.promote_if_needed().await;
            }
            Err(e) => {
                error!("Fatal error reading changes: {:?}", e);
                return Err(e.into());
            }
        }
    }
}

#[derive(Default)]
struct ReplicationTransactions {
    pending: HashMap<u32, Vec<decoderbufs::RowMessage>>,
}

impl ReplicationTransactions {
    fn push(
        &mut self,
        data: &[u8],
    ) -> Result<Option<Vec<decoderbufs::RowMessage>>, Box<dyn std::error::Error + Send + Sync>> {
        let message = decoderbufs::RowMessage::decode(data)?;
        let transaction_id = message.transaction_id.ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "logical replication message is missing its transaction ID",
            )
        })?;

        match message.op() {
            decoderbufs::Op::Begin => {
                if self.pending.contains_key(&transaction_id) {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        format!("duplicate BEGIN for transaction {transaction_id}"),
                    )
                    .into());
                }
                self.pending.insert(transaction_id, Vec::new());
                Ok(None)
            }
            decoderbufs::Op::Commit => {
                self.pending.remove(&transaction_id).map(Some).ok_or_else(|| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        format!("COMMIT without BEGIN for transaction {transaction_id}"),
                    )
                    .into()
                })
            }
            decoderbufs::Op::Insert | decoderbufs::Op::Update | decoderbufs::Op::Delete => {
                let Some(changes) = self.pending.get_mut(&transaction_id) else {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        format!("row change outside transaction {transaction_id}"),
                    )
                    .into());
                };
                changes.push(message);
                Ok(None)
            }
            op => Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("unsupported logical replication operation: {op:?}"),
            )
            .into()),
        }
    }
}

async fn process_decoderbufs_message(
    row_msg: &decoderbufs::RowMessage,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    registry: &Arc<ConnectionRegistry>,
    retrieval_jobs: &Arc<RetrievalJobIndex>,
    doc_index: &Arc<RwLock<DocIndex>>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let op = row_msg.op();
    
    match op {
        decoderbufs::Op::Insert => {
            if let Some((id, score_opt, ts_opt)) = extract_id_score_ts(&row_msg.new_tuple) {
                if let Some(score) = score_opt {
                    handle_insert(id, score, ts_opt.unwrap_or(0), range_index, storage, registry, retrieval_jobs, doc_index).await?;
                }
            }
        }
        decoderbufs::Op::Update => {
            let old = extract_id_score_ts(&row_msg.old_tuple);
            let newv = extract_id_score_ts(&row_msg.new_tuple);
            match (newv, old) {
                (Some((id_new, new_score_opt, new_ts_opt)), Some((_id_old, old_score_opt, _))) => {
                    match (new_score_opt, new_ts_opt) {
                        (Some(new_score), ts_opt) => {
                            handle_update(id_new, old_score_opt, new_score, ts_opt, range_index, storage, registry, retrieval_jobs, doc_index).await?;
                        }
                        (None, Some(ts)) => {
                            timestamp_only_update(id_new, ts, range_index, registry).await?;
                        }
                        _ => {}
                    }
                }
                (Some((id, new_score_opt, new_ts_opt)), None) => {
                    match (new_score_opt, new_ts_opt) {
                        (Some(new_score), ts_opt) => {
                            handle_update(id, None, new_score, ts_opt, range_index, storage, registry, retrieval_jobs, doc_index).await?;
                        }
                        (None, Some(ts)) => {
                            timestamp_only_update(id, ts, range_index, registry).await?;
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        decoderbufs::Op::Delete => {
            if let Some((id, old_score_opt, _)) = extract_id_score_ts(&row_msg.old_tuple) {
                if let Some(old_score) = old_score_opt {
                    handle_delete(id, old_score, range_index, storage, registry, retrieval_jobs, doc_index).await?;
                } else if let Some(id2) = extract_id(&row_msg.old_tuple) {
                    handle_delete_no_value(id2, range_index, storage, registry, retrieval_jobs, doc_index).await?;
                }
            } else if let Some(id) = extract_id(&row_msg.old_tuple) {
                handle_delete_no_value(id, range_index, storage, registry, retrieval_jobs, doc_index).await?;
            }
        }
        decoderbufs::Op::Begin | decoderbufs::Op::Commit => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "transaction marker reached row-change processing before commit",
            )
            .into());
        }
        _ => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("unsupported committed row operation: {op:?}"),
            )
            .into());
        }
    }
    Ok(())
}

fn extract_id_score_ts(tuple: &[decoderbufs::DatumMessage]) -> Option<(u32, Option<i32>, Option<i32>)> {
    let mut id: Option<u32> = None;
    let mut score: Option<i32> = None;
    let mut timestamp: Option<i32> = None;

    for datum in tuple {
        let col_name = datum.column_name.as_ref()?;
        
        match col_name.as_str() {
            "id" => {
                if let Some(decoderbufs::datum_message::Datum::DatumInt64(v)) = datum.datum {
                    if v >= 0 && v <= u32::MAX as i64 { id = Some(v as u32); }
                } else if let Some(decoderbufs::datum_message::Datum::DatumInt32(v)) = datum.datum {
                    if v >= 0 { id = Some(v as u32); }
                }
            }
            "score" => {
                if let Some(decoderbufs::datum_message::Datum::DatumInt32(s)) = datum.datum {
                    score = Some(s);
                } else if let Some(decoderbufs::datum_message::Datum::DatumInt64(s)) = datum.datum {
                    score = Some(s as i32);
                }
            }
            "timestamp" | "\"timestamp\"" => {
                if let Some(decoderbufs::datum_message::Datum::DatumInt32(t)) = datum.datum {
                    timestamp = Some(t);
                } else if let Some(decoderbufs::datum_message::Datum::DatumInt64(t)) = datum.datum {
                    timestamp = Some(t as i32);
                }
            }
            _ => {}
        }
    }
    let result = id.map(|idv| (idv, score, timestamp));
    if let Some((ref id_val, ref score_val, ref ts_val)) = result {
        info!("Extracted: id={}, score={:?}, timestamp={:?}", id_val, score_val, ts_val);
    }
    result
}

fn extract_id(tuple: &[decoderbufs::DatumMessage]) -> Option<u32> {
    for datum in tuple {
        if let Some(ref col_name) = datum.column_name {
            if col_name == "id" {
                if let Some(decoderbufs::datum_message::Datum::DatumInt64(v)) = datum.datum { info!("Extracted DELETE id={}", v); if v>=0 && v<=u32::MAX as i64 { return Some(v as u32); } }
                if let Some(decoderbufs::datum_message::Datum::DatumInt32(v)) = datum.datum { info!("Extracted DELETE id={}", v); if v>=0 { return Some(v as u32); } }
            }
        }
    }
    None
}

async fn handle_insert(
    id: u32,
    score: i32,
    timestamp: i32,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    registry: &Arc<ConnectionRegistry>,
    retrieval_jobs: &Arc<RetrievalJobIndex>,
    doc_index: &Arc<RwLock<DocIndex>>,
) -> ReplicationResult {
    // Compute added queries and update LMDB per (conn,query) while notifying per-connection
    use std::collections::{HashMap, HashSet};
    let added_queries = {
        let mut index = range_index.write().await;
        index.get_queries_for_change(id, None, score as f64, 1).added_to
    };
    let mut notified_connections = HashSet::new();
    if !added_queries.is_empty() {
        // Build per-connection list of added queries
        let mut per_conn_added: HashMap<u64, Vec<u32>> = HashMap::new();
        {
            let index = range_index.read().await;
            for qid in &added_queries {
                for conn in index.get_connections_for_query(*qid) {
                    per_conn_added.entry(conn).or_default().push(*qid);
                }
            }
        }
        // For each connection: add all (conn,qid,doc) and send a single Added
        for (conn_id, qids) in per_conn_added.iter() {
            storage.apply_document_transitions(*conn_id, id, qids, &[])?;
            let notification = Notification::Added { id, new: DocState { score: Some(score), timestamp: Some(timestamp) } };
            registry.notify(*conn_id, notification).await;
            notified_connections.insert(*conn_id);
        }
    }

    // Update doc index and notify retrieval waiting queries as Added
    {
        let mut di = doc_index.write().await;
        di.insert(id, score);
    }
    let waiting_queries: HashSet<u32> = retrieval_jobs.document_arrived(id).await.into_iter().collect();
    if !waiting_queries.is_empty() {
        let index = range_index.read().await;
        for qid in &waiting_queries {
            for conn in index.get_connections_for_query(*qid) {
                if notified_connections.insert(conn) {
                    let notification = Notification::Added {
                        id,
                        new: DocState { score: Some(score), timestamp: Some(timestamp) },
                    };
                    registry.notify(conn, notification).await;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection_registry::ConnectionRegistry;
    use crate::storage::SubscriptionStore;
    use uuid::Uuid;
    use std::fs;
    use std::path::PathBuf;
    use tokio::time::{timeout, Duration};

    fn encoded_message(op: decoderbufs::Op, transaction_id: u32) -> Vec<u8> {
        decoderbufs::RowMessage {
            transaction_id: Some(transaction_id),
            op: Some(op as i32),
            ..Default::default()
        }
        .encode_to_vec()
    }

    #[test]
    fn replication_transactions_release_changes_only_on_commit() {
        let mut transactions = ReplicationTransactions::default();
        let begin = encoded_message(decoderbufs::Op::Begin, 7);
        let insert = encoded_message(decoderbufs::Op::Insert, 7);
        let commit = encoded_message(decoderbufs::Op::Commit, 7);

        assert!(transactions.push(&begin).unwrap().is_none());
        assert!(transactions.push(&insert).unwrap().is_none());

        let committed = transactions.push(&commit).unwrap().unwrap();
        assert_eq!(committed.len(), 1);
        assert_eq!(committed[0].op(), decoderbufs::Op::Insert);
    }

    #[test]
    fn replication_transactions_reject_changes_without_begin() {
        let mut transactions = ReplicationTransactions::default();
        let insert = encoded_message(decoderbufs::Op::Insert, 9);

        assert!(transactions.push(&insert).is_err());
    }

    #[tokio::test]
    async fn change_event_insert_update_delete() {
        let registry = ConnectionRegistry::new();
        let range_index = Arc::new(RwLock::new(RangeQueryIndex::new(0, 1000)));
        let retrieval_jobs = Arc::new(RetrievalJobIndex::new());
        let temp_path: PathBuf = std::env::temp_dir().join(format!("store_test_{}", Uuid::new_v4()));
        fs::create_dir_all(&temp_path).unwrap();
        let store = Arc::new(SubscriptionStore::new(&temp_path).unwrap());
        let doc_index = Arc::new(RwLock::new(DocIndex::new()));

        // Register test connection
        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        let conn_id: u64 = 1;
        registry.register(conn_id.clone(), tx).await;

        // Add a query covering score range 40..80
        let qid = {
            let mut idx = range_index.write().await;
            let qid = idx.add_query(40.0, 5, 80.0);
            idx.subscribe_connection(conn_id, qid);
            qid
        };

        // A matching insertion should notify this connection once even when a retrieval job also waits for it.
        retrieval_jobs.register(1u32, qid).await;
        retrieval_jobs.rotate().await;

        handle_insert(1u32, 50, 0, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        {
            let idx = range_index.read().await;
            let tracked = idx.get_tracked_queries_for_document(1u32);
            assert!(tracked.contains(&qid));
        }
        let first = timeout(Duration::from_millis(500), rx.recv()).await.expect("insert timeout").expect("channel closed");
        if let Notification::Added { id, .. } = first {
            assert_eq!(id, 1u32);
        } else { panic!("Expected Added"); }
        assert!(rx.try_recv().is_err(), "matching query and retrieval job must not duplicate Added");

        handle_update(1u32, Some(50), 500, None, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let second = timeout(Duration::from_millis(500), rx.recv()).await.expect("update timeout").expect("channel closed");
        if let Notification::Removed { id, .. } = second {
            assert_eq!(id, 1u32);
        } else { panic!("Expected Removed"); }

        handle_delete(1u32, 500, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        // No further notification expected here since the doc was already removed
        let idx = range_index.read().await;
        let tracked = idx.get_tracked_queries_for_document(1u32);
        assert!(tracked.is_empty());
    }

    #[tokio::test]
    async fn overlapping_queries_count_notifications() {
        let registry = ConnectionRegistry::new();
        let range_index = Arc::new(RwLock::new(RangeQueryIndex::new(0, 1000)));
        let retrieval_jobs = Arc::new(RetrievalJobIndex::new());
        let temp_path: PathBuf = std::env::temp_dir().join(format!("store_test_overlap_{}", Uuid::new_v4()));
        fs::create_dir_all(&temp_path).unwrap();
        let store = Arc::new(SubscriptionStore::new(&temp_path).unwrap());
        let doc_index = Arc::new(RwLock::new(DocIndex::new()));

        // Register a test connection
        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        let conn_id: u64 = 2;
        registry.register(conn_id.clone(), tx).await;

        // Two overlapping queries for the same connection
        // q1: [20, 80], q2: [50, 120]
        let (q1, q2) = {
            let mut idx = range_index.write().await;
            let q1 = idx.add_query(20.0, 1_000_000, 80.0);
            let q2 = idx.add_query(50.0, 1_000_000, 120.0);
            idx.subscribe_connection(conn_id, q1);
            idx.subscribe_connection(conn_id, q2);
            (q1, q2)
        };

        // Insert doc within overlap => Added once
        handle_insert(500u32, 60, 0, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n1 = timeout(Duration::from_millis(500), rx.recv()).await.expect("added timeout").expect("channel closed");
        match n1 { Notification::Added { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Added") }
        // Ensure LMDB has both (conn,q,doc) entries reflected
        let docs_q1 = store.get_documents_for_query(conn_id, q1).unwrap();
        let docs_q2 = store.get_documents_for_query(conn_id, q2).unwrap();
        assert!(docs_q1.contains(&500));
        assert!(docs_q2.contains(&500));
        assert_eq!(store.get_connections_for_document(500).unwrap(), vec![conn_id]);

        // Move but still inside both => Updated
        handle_update(500u32, Some(60), 75, None, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n2 = timeout(Duration::from_millis(500), rx.recv()).await.expect("updated timeout").expect("channel closed");
        match n2 { Notification::Updated { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Updated") }

        // Move to match only q1 => Updated (count remains > 0)
        handle_update(500u32, Some(75), 45, None, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n3 = timeout(Duration::from_millis(500), rx.recv()).await.expect("updated timeout 2").expect("channel closed");
        match n3 { Notification::Updated { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Updated") }
        let docs_q1_after = store.get_documents_for_query(conn_id, q1).unwrap();
        let docs_q2_after = store.get_documents_for_query(conn_id, q2).unwrap();
        assert!(docs_q1_after.contains(&500));
        assert!(!docs_q2_after.contains(&500));
        assert_eq!(store.get_connections_for_document(500).unwrap(), vec![conn_id]);

        // Move out of all => Removed
        handle_update(500u32, Some(45), 10, None, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n4 = timeout(Duration::from_millis(500), rx.recv()).await.expect("removed timeout").expect("channel closed");
        match n4 { Notification::Removed { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Removed") }
        let docs_q1_none = store.get_documents_for_query(conn_id, q1).unwrap();
        let docs_q2_none = store.get_documents_for_query(conn_id, q2).unwrap();
        assert!(!docs_q1_none.contains(&500));
        assert!(!docs_q2_none.contains(&500));
        assert!(store.get_connections_for_document(500).unwrap().is_empty());

        // Move back into overlap => Added
        handle_update(500u32, Some(10), 55, None, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n5 = timeout(Duration::from_millis(500), rx.recv()).await.expect("added timeout 2").expect("channel closed");
        match n5 { Notification::Added { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Added") }

        handle_delete(500u32, 55, &range_index, &store, &registry, &retrieval_jobs, &doc_index).await.unwrap();
        let n6 = timeout(Duration::from_millis(500), rx.recv()).await.expect("removed timeout").expect("channel closed");
        match n6 { Notification::Removed { id, .. } => assert_eq!(id, 500), _ => panic!("Expected Removed") }
        assert!(rx.try_recv().is_err(), "a connection receives one removal despite overlapping queries");
    }
}

async fn handle_update(
    id: u32,
    old_score: Option<i32>,
    new_score: i32,
    new_timestamp: Option<i32>,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    registry: &Arc<ConnectionRegistry>,
    _retrieval_jobs: &Arc<RetrievalJobIndex>,
    doc_index: &Arc<RwLock<DocIndex>>,
) -> ReplicationResult {
    // Compute before/after queries and perform per-(conn,query) LMDB updates.
    use std::collections::{HashMap, HashSet};
    let (before_queries, added_queries, removed_queries) = {
        let mut idx = range_index.write().await;
        let before = idx.get_tracked_queries_for_document(id);
        let diff = idx.get_queries_for_change(id, old_score.map(|s| s as f64), new_score as f64, 1);
        (before, diff.added_to, diff.removed_from)
    };

    // Build per-connection before/after query sets
    let mut before_per_conn: HashMap<u64, HashSet<u32>> = HashMap::new();
    let mut after_per_conn: HashMap<u64, HashSet<u32>> = HashMap::new();
    {
        let index = range_index.read().await;
        // before
        for q in &before_queries {
            for c in index.get_connections_for_query(*q) {
                before_per_conn.entry(c).or_default().insert(*q);
            }
        }
        // after = before ∪ added - removed
        let mut after_queries: HashSet<u32> = before_queries.iter().cloned().collect();
        for q in &added_queries { after_queries.insert(*q); }
        for q in &removed_queries { after_queries.remove(q); }
        for q in &after_queries {
            for c in index.get_connections_for_query(*q) {
                after_per_conn.entry(c).or_default().insert(*q);
            }
        }
    }

    // Union of connections involved
    let all_conns: HashSet<u64> = before_per_conn.keys().cloned().chain(after_per_conn.keys().cloned()).collect();

    let mut refill_list: Vec<(u64, u32)> = Vec::new();
    for conn in all_conns {
        let before_set = before_per_conn.get(&conn).cloned().unwrap_or_default();
        let after_set = after_per_conn.get(&conn).cloned().unwrap_or_default();

        // Per-conn per-query delta
        let mut added_qs: Vec<u32> = after_set.difference(&before_set).cloned().collect();
        let mut removed_qs: Vec<u32> = before_set.difference(&after_set).cloned().collect();

        // Apply LMDB transitions
        storage.apply_document_transitions(conn, id, &added_qs, &removed_qs)?;

        let before_count = before_set.len();
        let after_count = after_set.len();

        // Notifications derived from per-connection counts
        if before_count == 0 && after_count > 0 {
            let notification = Notification::Added { id, new: DocState { score: Some(new_score), timestamp: new_timestamp } };
            registry.notify(conn, notification).await;
        } else if before_count > 0 && after_count == 0 {
            let notification = Notification::Removed { id, old: DocState { score: old_score, timestamp: None } };
            registry.notify(conn, notification).await;
        } else if after_count > 0 {
            let notification = Notification::Updated {
                id,
                old: DocState { score: old_score, timestamp: None },
                new: DocState { score: Some(new_score), timestamp: new_timestamp },
            };
            registry.notify(conn, notification).await;
        }

        // Collect removals for proactive hole-filling after doc_index is updated.
        for q in removed_qs { refill_list.push((conn, q)); }
    }
    // Update doc index score
    {
        let mut di = doc_index.write().await;
        if let Some(old) = old_score { di.update(id, old, new_score); } else { di.insert(id, new_score); }
    }

    // Run refills now that doc_index reflects the new score
    for (conn, q) in refill_list {
        refill_deficit(conn, q, range_index, storage, doc_index, registry).await?;
    }
    Ok(())
}

/// Refill a (connection, query) pair up to its configured num_docs using DocIndex as source.
async fn refill_deficit(
    connection_id: u64,
    query_id: u32,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    doc_index: &Arc<RwLock<DocIndex>>,
    registry: &Arc<ConnectionRegistry>,
) -> ReplicationResult {
    // Fetch query definition
    let (min_f, max_f, limit_i64) = {
        let idx = range_index.read().await;
        if let Some(q) = idx.get_query(query_id) {
            (q.min_value, q.max_value, q.num_docs)
        } else {
            return Ok(());
        }
    };
    if limit_i64 >= i64::MAX / 2 { return Ok(()); } // treat "infinite" as no refill needed
    if limit_i64 <= 0 { return Ok(()); }
    let limit = limit_i64 as usize;

    // Current docs for this (conn, query)
    let current = storage.get_documents_for_query(connection_id, query_id)
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::Other, error.to_string()))?;
    if current.len() >= limit { return Ok(()); }
    let deficit = limit - current.len();

    // Build skip set
    let skip: std::collections::HashSet<u32> = current.into_iter().collect();
    // Compute numeric bounds
    let min = if min_f <= i32::MIN as f64 { i32::MIN } else { min_f as i32 };
    let max = if max_f.is_infinite() && max_f.is_sign_positive() { i32::MAX } else { max_f as i32 };

    // Get candidates from DocIndex
    let candidates = {
        let di = doc_index.read().await;
        di.iter_range(min, max, &skip, deficit)
    };

    for (doc_id, score) in candidates {
        storage.add_document_to_connection(connection_id, query_id, doc_id)?;
        let notification = Notification::Added { id: doc_id, new: DocState { score: Some(score), timestamp: None } };
        registry.notify(connection_id, notification).await;
    }
    Ok(())
}

async fn handle_delete(
    id: u32,
    old_score: i32,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    registry: &Arc<ConnectionRegistry>,
    _retrieval_jobs: &Arc<RetrievalJobIndex>,
    doc_index: &Arc<RwLock<DocIndex>>,
) -> ReplicationResult {
    // Remove from index and notify 'Removed' per connection
    let query_ids = {
        let mut index = range_index.write().await;
        index.remove_document(id, old_score as f64, 1)
    };
    let mut connections: HashMap<u64, Vec<u32>> = HashMap::new();
    {
        let index = range_index.read().await;
        for qid in &query_ids {
            for conn_id in index.get_connections_for_query(*qid) {
                connections.entry(conn_id).or_default().push(*qid);
            }
        }
    }
    {
        let mut di = doc_index.write().await;
        di.delete(id, old_score);
    }
    for (conn_id, qids) in &connections {
        storage.apply_document_transitions(*conn_id, id, &[], qids)?;
    }
    for (conn_id, qids) in connections {
        let notification = Notification::Removed { id, old: DocState { score: Some(old_score), timestamp: None } };
        registry.notify(conn_id, notification).await;
        for qid in qids {
            refill_deficit(conn_id, qid, range_index, storage, doc_index, registry).await?;
        }
    }
    Ok(())
}

async fn handle_delete_no_value(
    id: u32,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    storage: &Arc<SubscriptionStore>,
    registry: &Arc<ConnectionRegistry>,
    _retrieval_jobs: &Arc<RetrievalJobIndex>,
    doc_index: &Arc<RwLock<DocIndex>>,
) -> ReplicationResult {
    let query_ids = {
        let index = range_index.read().await;
        index.get_tracked_queries_for_document(id)
    };
    let mut connections: HashMap<u64, Vec<u32>> = HashMap::new();
    {
        let index = range_index.read().await;
        for qid in &query_ids {
            for conn_id in index.get_connections_for_query(*qid) {
                connections.entry(conn_id).or_default().push(*qid);
            }
        }
    }
    {
        let mut di = doc_index.write().await;
        di.delete(id, 0);
    }
    for (conn_id, qids) in &connections {
        storage.apply_document_transitions(*conn_id, id, &[], qids)?;
    }
    for (conn_id, qids) in connections {
        let notification = Notification::Removed { id, old: DocState { score: None, timestamp: None } };
        registry.notify(conn_id, notification).await;
        for qid in qids {
            refill_deficit(conn_id, qid, range_index, storage, doc_index, registry).await?;
        }
    }
    Ok(())
}

async fn timestamp_only_update(
    id: u32,
    timestamp: i32,
    range_index: &Arc<RwLock<RangeQueryIndex>>,
    registry: &Arc<ConnectionRegistry>,
) -> ReplicationResult {
    let query_ids = {
        let index = range_index.read().await;
        index.get_tracked_queries_for_document(id)
    };
    let connections: HashSet<u64> = {
        let index = range_index.read().await;
        query_ids.iter()
            .flat_map(|query_id| index.get_connections_for_query(*query_id))
            .collect()
    };
    for conn_id in connections {
        let notification = Notification::Updated {
            id,
            old: DocState { score: None, timestamp: None },
            new: DocState { score: None, timestamp: Some(timestamp) },
        };
        registry.notify(conn_id, notification).await;
    }
    Ok(())
}
