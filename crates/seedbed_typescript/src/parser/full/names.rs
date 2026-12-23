use super::{Items, Kind as K, Node, NodeId, Parser};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
enum Status {
    Present,
    Missing,
    Earlier,
}

#[derive(Clone, Copy)]
struct Summary {
    all: Status,
    body: Status,
}

struct Table {
    base: usize,
    entries: Vec<Summary>,
}

fn join(a: Status, b: Status) -> Status {
    match a {
        Status::Present => b,
        Status::Missing => Status::Missing,
        Status::Earlier => Status::Earlier,
    }
}

fn name(start: usize, stop: usize) -> Status {
    if start == stop {
        Status::Missing
    } else {
        Status::Present
    }
}

fn plain(all: Status) -> Summary {
    Summary { all, body: all }
}

fn parameter(modifiers: Status, body: Status) -> Summary {
    Summary {
        all: join(modifiers, body),
        body,
    }
}

impl Table {
    fn get(&self, id: NodeId) -> Summary {
        if id.0 < self.base {
            return plain(Status::Earlier);
        }
        let index = id.0 - self.base;
        if index < self.entries.len() {
            self.entries[index]
        } else {
            plain(Status::Missing)
        }
    }

    fn child(&self, id: NodeId) -> Status {
        self.get(id).all
    }

    fn optional(&self, id: Option<NodeId>) -> Status {
        match id {
            Some(i) => self.child(i),
            None => Status::Present,
        }
    }

    fn items(&self, xs: &Items) -> Status {
        let mut i = 0;
        while i < xs.values.len() {
            let item = self.child(xs.values[i]);
            if !matches!(item, Status::Present) {
                return item;
            }
            i += 1;
        }
        Status::Present
    }

    fn optional_items(&self, xs: &Option<Items>) -> Status {
        match xs {
            Some(items) => self.items(items),
            None => Status::Present,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Status, Table, join, name, parameter, plain};
    use crate::parser::full::{Items, NodeId};
    use crate::text::Span;
    use alloc::vec;

    #[test]
    fn only_a_referenced_node_before_the_checkpoint_needs_an_earlier_scan() {
        let t = Table {
            base: 2,
            entries: vec![plain(name(4, 4)), plain(name(4, 5))],
        };
        let mut xs = Items {
            span: Span { start: 4, stop: 5 },
            values: vec![NodeId(3)],
            trailing_comma: false,
        };
        assert!(matches!(t.items(&xs), Status::Present));
        xs.values.push(NodeId(1));
        assert!(matches!(t.items(&xs), Status::Earlier));
        xs.values[0] = NodeId(2);
        assert!(matches!(t.items(&xs), Status::Missing));
        assert!(matches!(t.optional(None), Status::Present));
        assert!(matches!(t.optional_items(&None), Status::Present));
        assert!(matches!(t.child(NodeId(4)), Status::Missing));
    }

    #[test]
    fn replacing_modifiers_retains_missing_names_in_the_parameter_body_only() {
        let outside = parameter(Status::Missing, Status::Present);
        assert!(matches!(outside.all, Status::Missing));
        assert!(matches!(
            join(Status::Present, outside.body),
            Status::Present
        ));
        let inside = parameter(Status::Present, Status::Missing);
        assert!(matches!(
            join(Status::Present, inside.body),
            Status::Missing
        ));
    }
}
