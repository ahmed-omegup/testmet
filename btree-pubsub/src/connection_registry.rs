use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::{RwLock, mpsc};
use serde::{Serialize};
use tracing::warn;

#[derive(Debug, Clone, Serialize)]
pub struct DocState {
    pub score: Option<i32>,
    pub timestamp: Option<i32>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "type")]
pub enum Notification {
    #[serde(rename = "added")]
    Added { id: u32, new: DocState },
    #[serde(rename = "updated")]
    Updated { id: u32, old: DocState, new: DocState },
    #[serde(rename = "removed")]
    Removed { id: u32, old: DocState },
}

pub type NotificationSender = mpsc::UnboundedSender<Notification>;

// Removed complex ChangeEvent/document meta now that multiplexing emits direct per-connection doc events.

/// Registry of active WebSocket connections
pub struct ConnectionRegistry {
    connections: RwLock<HashMap<u64, NotificationSender>>,
}

impl ConnectionRegistry {
    pub fn new() -> Arc<Self> {
        Arc::new(Self {
            connections: RwLock::new(HashMap::new()),
        })
    }

    /// Register a new connection
    pub async fn register(&self, connection_id: u64, sender: NotificationSender) {
        let mut conns = self.connections.write().await;
        conns.insert(connection_id, sender);
    }

    /// Unregister a connection
    pub async fn unregister(&self, connection_id: u64) {
        let mut conns = self.connections.write().await;
        conns.remove(&connection_id);
    }

    /// Send notification to a specific connection
    pub async fn notify(
        &self,
        connection_id: u64,
        notification: Notification,
    ) {
        let mut conns = self.connections.write().await;
        if let Some(error) = conns
            .get(&connection_id)
            .and_then(|sender| sender.send(notification).err())
        {
            warn!("Notification channel closed for connection {}: {}", connection_id, error);
            conns.remove(&connection_id);
        }
    }

    /// Send notification to multiple connections
    pub async fn notify_many(
        &self,
        connection_ids: &[u64],
        notification: Notification,
    ) {
        let mut conns = self.connections.write().await;
        let mut failed_connections = Vec::new();
        for conn_id in connection_ids {
            if let Some(sender) = conns.get(conn_id) {
                if let Err(error) = sender.send(notification.clone()) {
                    warn!("Notification channel closed for connection {}: {}", conn_id, error);
                    failed_connections.push(*conn_id);
                }
            }
        }
        for connection_id in failed_connections {
            conns.remove(&connection_id);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn notify_removes_a_closed_connection_channel() {
        let registry = ConnectionRegistry::new();
        let (sender, receiver) = mpsc::unbounded_channel();
        registry.register(1, sender).await;
        drop(receiver);

        let notification = Notification::Removed {
            id: 7,
            old: DocState {
                score: Some(12),
                timestamp: None,
            },
        };
        registry.notify(1, notification).await;
        assert!(!registry.connections.read().await.contains_key(&1));
    }
}
