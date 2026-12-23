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

fn named(t: &Table, kind: &K) -> Status {
    if let K::ImportClause {
        name,
        named_bindings,
        ..
    } = kind
    {
        return join(t.optional(*name), t.optional(*named_bindings));
    }
    if let K::ImportSpecifier {
        property_name,
        name,
        ..
    }
    | K::ExportSpecifier {
        property_name,
        name,
        ..
    } = kind
    {
        return join(t.optional(*property_name), t.child(*name));
    }
    if let K::JsxNamespacedName {
        namespace: parent,
        name,
    }
    | K::PropertyAccessExpression {
        expression: parent,
        name,
    } = kind
    {
        return join(t.child(*parent), t.child(*name));
    }
    Status::Missing
}

fn compound(t: &Table, kind: &K) -> Status {
    if let K::ConditionalExpression(test, question, yes, colon, no) = kind {
        return join(
            t.child(*test),
            join(
                t.child(*question),
                join(t.child(*yes), join(t.child(*colon), t.child(*no))),
            ),
        );
    }
    if let K::BindingElement {
        dot_dot_dot_token,
        property_name,
        name,
        initializer,
    } = kind
    {
        return join(
            t.optional(*dot_dot_dot_token),
            join(
                t.optional(*property_name),
                join(t.child(*name), t.optional(*initializer)),
            ),
        );
    }
    Status::Missing
}

fn arrow(t: &Table, kind: &K) -> Status {
    if let K::SimpleArrow {
        modifier,
        parameter,
        marker,
        body,
        ..
    } = kind
    {
        return join(
            t.optional(*modifier),
            join(t.child(*parameter), join(t.child(*marker), t.child(*body))),
        );
    }
    if let K::ParenArrow {
        modifier,
        type_parameters,
        parameters,
        result,
        marker,
        body,
        ..
    } = kind
    {
        let end = join(t.optional(*result), join(t.child(*marker), t.child(*body)));
        let rest = join(t.items(parameters), end);
        return join(
            t.optional(*modifier),
            join(t.optional_items(type_parameters), rest),
        );
    }
    Status::Missing
}

fn declaration(t: &Table, n: &Node) -> Summary {
    if let K::ThisParameter { name_stop, ty } = n.kind {
        return plain(join(name(n.span.start, name_stop), t.optional(ty)));
    }
    if let K::ModifiedParameter { modifiers, value } = &n.kind {
        return parameter(t.items(modifiers), t.get(*value).body);
    }
    if let K::Parameter {
        modifiers,
        dots,
        name,
        question,
        ty,
        init,
    } = &n.kind
    {
        let end = join(
            t.optional(*question),
            join(t.optional(*ty), t.optional(*init)),
        );
        let body = join(t.optional(*dots), join(t.child(*name), end));
        return parameter(t.optional_items(modifiers), body);
    }
    if let K::TypeParameter {
        modifiers,
        name,
        constraint,
        default_type,
        expression,
    } = &n.kind
    {
        let end = join(
            t.optional(*constraint),
            join(t.optional(*default_type), t.optional(*expression)),
        );
        return plain(join(t.optional_items(modifiers), join(t.child(*name), end)));
    }
    plain(Status::Missing)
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
