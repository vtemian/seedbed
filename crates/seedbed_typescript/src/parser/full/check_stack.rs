use alloc::vec::Vec;

use super::NodeId;
use crate::text::Span;

#[derive(Clone, Copy)]
pub enum Handle {
    Source,
    Eof,
    Arena(NodeId),
    Virtual { owner: NodeId, part: usize },
}

#[derive(Clone, Copy)]
pub struct Role(pub usize);

#[derive(Clone, Copy)]
pub struct Cursor {
    pub slot: usize,
    pub item: usize,
}

#[derive(Clone, Copy)]
pub struct Edge {
    pub child: Handle,
    pub role: Role,
    pub rest: Cursor,
}

#[derive(Clone, Copy)]
pub struct Frame {
    pub parent: Handle,
    pub role: Role,
    pub rest: Cursor,
}

pub struct Stack {
    slots: Vec<Frame>,
    live: usize,
}

impl Stack {
    fn push(&mut self, frame: Frame) {
        if self.live < self.slots.len() {
            self.slots[self.live] = frame;
        } else {
            self.slots.push(frame);
        }
        self.live += 1;
    }

    fn pop(&mut self) -> Option<Frame> {
        if self.live == 0 {
            return None;
        }
        self.live -= 1;
        Some(self.slots[self.live])
    }

    #[must_use]
    pub fn ancestor(&self, distance: usize) -> Option<Frame> {
        if distance >= self.live {
            return None;
        }
        Some(self.slots[self.live - 1 - distance])
    }

    #[must_use]
    pub fn depth(&self) -> usize {
        self.live
    }
}

#[derive(Clone, Copy)]
pub struct Issue {
    pub priority: usize,
    pub span: Span,
}

#[must_use]
pub fn earlier(best: Option<Issue>, hit: Option<Issue>) -> Option<Issue> {
    match (best, hit) {
        (None, r) => r,
        (l, None) => l,
        (Some(l), Some(r)) => {
            if l.span.start == r.span.start {
                return if l.priority <= r.priority {
                    Some(l)
                } else {
                    Some(r)
                };
            }
            if l.span.start < r.span.start {
                Some(l)
            } else {
                Some(r)
            }
        }
    }
}

pub trait View {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge>;
    fn visit(&self, node: Handle, path: &Stack, best: Option<Issue>) -> Option<Issue>;
}

pub enum Limit {
    Capacity,
}

enum Task {
    Enter(Handle),
    Next(Handle, Cursor),
}

pub fn walk<V: View>(view: &V, limit: usize) -> Result<Option<Issue>, Limit> {
    let stack = Stack {
        slots: Vec::new(),
        live: 0,
    };
    resume(view, limit, Task::Enter(Handle::Source), stack, None)
}

fn resume<V: View>(
    view: &V,
    limit: usize,
    mut task: Task,
    mut stack: Stack,
    mut best: Option<Issue>,
) -> Result<Option<Issue>, Limit> {
    loop {
        match task {
            Task::Enter(node) => {
                best = view.visit(node, &stack, best);
                task = Task::Next(node, Cursor { slot: 0, item: 0 });
            }
            Task::Next(parent, cursor) => match view.next(parent, cursor) {
                Some(edge) => {
                    if stack.live == limit {
                        return Err(Limit::Capacity);
                    }
                    stack.push(Frame {
                        parent,
                        role: edge.role,
                        rest: edge.rest,
                    });
                    task = Task::Enter(edge.child);
                }
                None => match stack.pop() {
                    Some(top) => task = Task::Next(top.parent, top.rest),
                    None => return Ok(best),
                },
            },
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/check_stack_tests.rs"]
mod tests;
