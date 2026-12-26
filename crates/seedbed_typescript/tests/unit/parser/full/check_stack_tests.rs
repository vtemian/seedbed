extern crate std;

use std::sync::Mutex;

use super::{
    Cursor, Edge, Handle, Issue, Limit, NodeId, Progress, Role, Span, Stack, Vec, View, earlier,
    walk,
};

type Record = (usize, Option<usize>, Option<usize>);

fn issue(priority: usize, start: usize, stop: usize) -> Issue {
    Issue {
        priority,
        span: Span { start, stop },
    }
}

fn edge(child: Handle, role: usize, slot: usize, item: usize) -> Edge {
    Edge {
        child,
        role: Role(role),
        rest: Cursor { slot, item },
    }
}

struct Sample {
    visits: Mutex<Vec<Record>>,
}

impl View for Sample {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        match (parent, cursor.slot, cursor.item) {
            (Handle::Source, 0, 0) => Some(edge(Handle::Arena(NodeId(0)), 1, 0, 1)),
            (Handle::Source, 0, 1) => Some(edge(Handle::Arena(NodeId(4)), 1, 1, 0)),
            (Handle::Source, 1, 0) => Some(edge(Handle::Eof, 2, 2, 0)),
            (Handle::Arena(NodeId(0)), 0, 0) => Some(edge(
                Handle::Virtual {
                    owner: NodeId(0),
                    part: 0,
                },
                3,
                2,
                0,
            )),
            (Handle::Arena(NodeId(0)), 2, 0) => Some(edge(Handle::Arena(NodeId(4)), 4, 3, 0)),
            _ => None,
        }
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let role = |i| path.ancestor(i).map(|f| f.role.0);
        let (tag, hit) = match node {
            Handle::Source => (0, None),
            Handle::Arena(NodeId(0)) => (1, Some(issue(0, 10, 11))),
            Handle::Virtual {
                owner: NodeId(0),
                part: 0,
            } => (2, Some(issue(91, 4, 5))),
            Handle::Arena(NodeId(4)) => (3, Some(issue(85, 4, 4 + path.depth()))),
            Handle::Eof => (4, Some(issue(85, 4, 4))),
            Handle::Arena(_) | Handle::Virtual { .. } => panic!("unexpected node"),
        };
        self.visits.lock().unwrap().push((tag, role(0), role(1)));
        assert!(path.ancestor(path.depth()).is_none());
        assert!(path.ancestor(usize::MAX).is_none());
        Progress {
            best: earlier(progress.best, hit),
            memo: progress.memo,
        }
    }
}

#[test]
fn restored_paths_and_stable_winner() {
    let sample = Sample {
        visits: Mutex::new(Vec::new()),
    };
    assert!(matches!(
        walk(&sample, 2),
        Ok(Some(Issue {
            priority: 85,
            span: Span { start: 4, stop: 6 },
        }))
    ));
    assert_eq!(
        *sample.visits.lock().unwrap(),
        [
            (0, None, None),
            (1, Some(1), None),
            (2, Some(3), Some(1)),
            (3, Some(4), Some(1)),
            (3, Some(1), None),
            (4, Some(2), None),
        ]
    );
}

struct Tree {
    width: usize,
    depth: usize,
    edges: Mutex<usize>,
    visits: Mutex<usize>,
}

impl View for Tree {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        *self.edges.lock().unwrap() += 1;
        let level = match parent {
            Handle::Arena(NodeId(n)) => n,
            Handle::Source => 0,
            Handle::Eof | Handle::Virtual { .. } => panic!("unexpected node"),
        };
        if level == self.depth || cursor.item == self.width {
            return None;
        }
        Some(edge(
            Handle::Arena(NodeId(level + 1)),
            0,
            0,
            cursor.item + 1,
        ))
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        *self.visits.lock().unwrap() += 1;
        if let Handle::Arena(NodeId(n)) = node {
            assert_eq!(path.depth(), n);
        }
        progress
    }
}

#[test]
fn one_cursor_advance_per_edge_and_one_end_per_node() {
    for (width, depth) in [(0, 0), (1, 10_000), (10_000, 1)] {
        let tree = Tree {
            width,
            depth,
            edges: Mutex::new(0),
            visits: Mutex::new(0),
        };
        assert!(matches!(walk(&tree, depth), Ok(None)));
        let visits = 1 + width * depth;
        assert_eq!(tree.edges.into_inner().unwrap(), 2 * visits - 1);
        assert_eq!(tree.visits.into_inner().unwrap(), visits);
    }
}

#[test]
fn exhaustion_takes_precedence_over_prefix_diagnostic() {
    let sample = Sample {
        visits: Mutex::new(Vec::new()),
    };
    assert!(matches!(walk(&sample, 1), Err(Limit::Capacity)));
    assert_eq!(sample.visits.lock().unwrap().len(), 2);
}

#[test]
fn handles_are_the_same_only_with_equal_parts() {
    let arena = |i| Handle::Arena(NodeId(i));
    let part = |i, part| Handle::Virtual {
        owner: NodeId(i),
        part,
    };
    let handles = [
        Handle::Source,
        Handle::Eof,
        arena(1),
        arena(2),
        part(1, 0),
        part(1, 1),
        part(2, 0),
    ];
    for (i, a) in handles.into_iter().enumerate() {
        for (j, b) in handles.into_iter().enumerate() {
            assert_eq!(a.same(b), i == j);
        }
    }
}
