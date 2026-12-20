use alloc::vec::Vec;

use crate::tree::children::{Children, WalkError};
use crate::tree::{Arena, NodeId};

#[derive(Clone, Copy)]
pub enum Event {
    Enter(NodeId),
    Leave(NodeId),
}

pub struct Walk {
    start: Option<NodeId>,
    path: Vec<Children>,
    live: usize,
}

impl Walk {
    #[must_use]
    pub fn from_root(root: NodeId) -> Self {
        Self {
            start: Some(root),
            path: Vec::new(),
            live: 0,
        }
    }

    fn enter(&mut self, id: NodeId) -> Event {
        let frame = Children::of(id);
        if self.live < self.path.len() {
            self.path[self.live] = frame;
        } else {
            self.path.push(frame);
        }
        self.live += 1;
        Event::Enter(id)
    }

    pub fn next(&mut self, arena: &Arena) -> Result<Option<Event>, WalkError> {
        if let Some(root) = self.start {
            if arena.node(root).is_none() {
                return Err(WalkError::InvalidNode);
            }
            self.start = None;
            return Ok(Some(self.enter(root)));
        }
        if self.live == 0 {
            return Ok(None);
        }
        let top = self.live - 1;
        let mut frame = self.path[top];
        if let Some(id) = frame.next(arena)? {
            self.path[top] = frame;
            Ok(Some(self.enter(id)))
        } else {
            self.live = top;
            Ok(Some(Event::Leave(frame.parent)))
        }
    }
}
