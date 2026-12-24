use super::{Access, FunctionFields, Items, Kind as K, Node, NodeId, Parser};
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

    #[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
    fn optional_items(&self, xs: &Option<Items>) -> Status {
        match xs {
            Some(items) => self.items(items),
            None => Status::Present,
        }
    }
}

fn action(t: &Table, question: Option<NodeId>, part: &Access) -> Status {
    let tail = match part {
        Access::Call(types, args) => join(t.optional_items(types), t.items(args)),
        Access::Tagged(types, tag) => join(t.optional_items(types), t.child(*tag)),
        Access::Property(i) | Access::Element(i) => t.child(*i),
        Access::NonNull => return Status::Present,
    };
    join(t.optional(question), tail)
}

fn jsx_status(t: &Table, kind: &K) -> Status {
    if let K::JsxOpeningElement(name, types, attrs) | K::JsxSelfClosingElement(name, types, attrs) =
        kind
    {
        return join(
            t.child(*name),
            join(t.optional_items(types), t.child(*attrs)),
        );
    }
    if let K::JsxElement(open, children, close) | K::JsxFragment(open, children, close) = kind {
        return join(t.child(*open), join(t.items(children), t.child(*close)));
    }
    if let K::JsxAttribute(name, value) = kind {
        return join(t.child(*name), t.optional(*value));
    }
    if let K::JsxExpression(marker, value) = kind {
        return join(t.optional(*marker), t.optional(*value));
    }
    Status::Missing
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
    jsx_status(t, kind)
}

fn compound(t: &Table, kind: &K) -> Status {
    if let K::ImportType {
        argument,
        attributes,
        qualifier,
        arguments,
    } = kind
    {
        return join(
            t.child(*argument),
            join(
                t.optional(*attributes),
                join(t.optional(*qualifier), t.optional_items(arguments)),
            ),
        );
    }
    if let K::NamedTupleMember {
        dots,
        name,
        question,
        ty,
    } = kind
    {
        return join(
            t.optional(*dots),
            join(t.child(*name), join(t.optional(*question), t.child(*ty))),
        );
    }
    if let K::MappedType {
        readonly,
        parameter,
        name,
        question,
        ty,
        members,
    } = kind
    {
        return join(
            t.optional(*readonly),
            join(
                t.child(*parameter),
                join(
                    t.optional(*name),
                    join(
                        t.optional(*question),
                        join(t.optional(*ty), t.items(members)),
                    ),
                ),
            ),
        );
    }
    if let K::TypePredicate {
        modifier,
        subject,
        ty,
    } = kind
    {
        return join(
            t.optional(*modifier),
            join(t.child(*subject), t.optional(*ty)),
        );
    }
    if let K::ConditionalType(check, bound, yes, no) = kind {
        return join(
            t.child(*check),
            join(t.child(*bound), join(t.child(*yes), t.child(*no))),
        );
    }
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

fn function_status(t: &Table, fields: &FunctionFields, body: Status) -> Status {
    join(
        t.optional(fields.name),
        join(
            t.optional_items(&fields.types),
            join(
                t.items(&fields.parameters),
                join(t.optional(fields.result), body),
            ),
        ),
    )
}

fn callable(t: &Table, kind: &K) -> Status {
    if let K::FunctionType {
        type_parameters,
        parameters,
        result,
    } = kind
    {
        return join(
            t.optional_items(type_parameters),
            join(t.items(parameters), t.child(*result)),
        );
    }
    if let K::ConstructorType {
        modifier,
        type_parameters,
        parameters,
        result,
        ..
    } = kind
    {
        let end = join(t.items(parameters), t.child(*result));
        return join(
            t.optional(*modifier),
            join(t.optional_items(type_parameters), end),
        );
    }
    Status::Missing
}

fn declaration(t: &Table, kind: &K) -> Status {
    if let K::PropertyDeclaration {
        name,
        bang,
        ty,
        init,
        ..
    } = kind
    {
        return join(
            t.child(*name),
            join(t.optional(*bang), join(t.optional(*ty), t.optional(*init))),
        );
    }
    if let K::ClassDeclaration(id, ts, cs, ms) = kind {
        let rest = join(t.optional_items(cs), t.items(ms));
        return join(t.optional(*id), join(t.optional_items(ts), rest));
    }
    if let K::ClassExpression(mods, id, ts, cs, ms) = kind {
        let rest = join(t.optional_items(cs), t.items(ms));
        let tail = join(t.optional(*id), join(t.optional_items(ts), rest));
        return join(t.optional_items(mods), tail);
    }
    if let K::InterfaceDeclaration(id, ts, cs, ms) = kind {
        let rest = join(t.optional_items(cs), t.items(ms));
        return join(t.child(*id), join(t.optional_items(ts), rest));
    }
    if let K::TypeAliasDeclaration(id, ts, body) = kind {
        return join(t.child(*id), join(t.optional_items(ts), t.child(*body)));
    }
    if let K::VariableDeclaration {
        name,
        bang,
        ty,
        init,
    } = kind
    {
        let tail = join(t.optional(*bang), join(t.optional(*ty), t.optional(*init)));
        return join(t.child(*name), tail);
    }
    Status::Missing
}

fn parameters(t: &Table, n: &Node) -> Summary {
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

fn signature(t: &Table, kind: &K) -> Status {
    if let K::MethodSignature(key, question, types, ps, result) = kind {
        return join(
            t.child(*key),
            join(
                t.optional(*question),
                join(
                    t.optional_items(types),
                    join(t.items(ps), t.optional(*result)),
                ),
            ),
        );
    }
    if let K::PropertySignature(key, question, ty, init) = kind {
        return join(
            t.child(*key),
            join(
                t.optional(*question),
                join(t.optional(*ty), t.optional(*init)),
            ),
        );
    }
    if let K::IndexSignature(ps, result) = kind {
        return join(t.items(ps), t.optional(*result));
    }
    if let K::CallSignature(types, ps, result) | K::ConstructSignature(types, ps, result) = kind {
        return join(
            t.optional_items(types),
            join(t.items(ps), t.optional(*result)),
        );
    }
    if let K::GetAccessor(key, types, ps, ty, body) | K::SetAccessor(key, types, ps, ty, body) =
        kind
    {
        return join(
            t.child(*key),
            join(
                t.optional_items(types),
                join(t.items(ps), join(t.optional(*ty), t.optional(*body))),
            ),
        );
    }
    Status::Missing
}

fn statement(t: &Table, kind: &K) -> Status {
    if let K::IfStatement(test, yes, no) = kind {
        return join(t.child(*test), join(t.child(*yes), t.optional(*no)));
    }
    if let K::ForStatement(init, test, step, body) = kind {
        let tail = join(t.optional(*step), t.child(*body));
        return join(t.optional(*init), join(t.optional(*test), tail));
    }
    if let K::ForInStatement(init, expr, body) | K::ForOfStatement(_, init, expr, body) = kind {
        return join(t.child(*init), join(t.child(*expr), t.child(*body)));
    }
    if let K::TryStatement(block, caught, last) = kind {
        return join(
            t.child(*block),
            join(t.optional(*caught), t.optional(*last)),
        );
    }
    if let K::CatchClause(decl, block) = kind {
        return join(t.optional(*decl), t.child(*block));
    }
    Status::Missing
}

fn object_status(t: &Table, body: &super::ObjectBody) -> Status {
    join(
        t.optional_items(&body.types),
        join(
            t.items(&body.parameters),
            join(t.optional(body.result), t.optional(body.body)),
        ),
    )
}

fn object_member(t: &Table, kind: &K) -> Status {
    if let K::PropertyAssignment(ms, field, value) = kind {
        return join(
            t.optional_items(ms),
            join(t.child(field.name), t.child(*value)),
        );
    }
    if let K::ShorthandPropertyAssignment(ms, field, _, value) = kind {
        return join(
            t.optional_items(ms),
            join(t.child(field.name), t.optional(*value)),
        );
    }
    if let K::ValueGetter(ms, key, body) | K::ValueSetter(ms, key, body) = kind {
        return join(
            t.optional_items(ms),
            join(t.child(*key), object_status(t, body)),
        );
    }
    if let K::MethodDeclaration(ms, _, field, body) = kind {
        return join(
            t.optional_items(ms),
            join(t.child(field.name), object_status(t, body)),
        );
    }
    Status::Missing
}

fn module_status(t: &Table, kind: &K) -> Status {
    if let K::ImportDeclaration(clause, src, attrs) = kind {
        return join(t.optional(*clause), join(t.child(*src), t.optional(*attrs)));
    }
    if let K::ExportDeclaration(_, clause, src, attrs) = kind {
        return join(
            t.optional(*clause),
            join(t.optional(*src), t.optional(*attrs)),
        );
    }
    if let K::ModuleDeclaration { name, body, .. } = kind {
        return join(t.child(*name), t.optional(*body));
    }
    Status::Missing
}

fn inspect(t: &Table, n: &Node) -> Summary {
    let all = match &n.kind {
        K::Identifier | K::MissingTypeReference | K::JsDocFunctionReference => {
            name(n.span.start, n.span.stop)
        }
        K::JsDocFunctionType(xs, result) => join(t.items(xs), t.optional(*result)),
        K::JsDocParameter(name, ty) => join(t.optional(*name), t.child(*ty)),
        #[rustfmt::skip]
        K::PrivateIdentifier | K::ThisKeyword | K::ThisType | K::AsyncKeyword
        | K::IntrinsicKeyword | K::KeywordType(_) | K::Modifier(_) | K::SuperKeyword | K::NullKeyword
        | K::TrueKeyword | K::FalseKeyword | K::NoSubstitutionTemplateLiteral
        | K::TemplateHead | K::TemplateMiddle | K::TemplateTail | K::NumericLiteral
        | K::BigIntLiteral | K::StringLiteral { .. } | K::RegularExpressionLiteral
        | K::EmptyStatement | K::DebuggerStatement | K::EqualsGreaterThanToken
        | K::SemicolonClassElement | K::OmittedExpression | K::DotDotDotToken
        | K::ExclamationToken | K::QuestionToken | K::QuestionDotToken | K::ColonToken
        | K::ReadonlyKeyword | K::PlusToken | K::MinusToken | K::JsDocAllType
        | K::JsDocUnknownType | K::JsDocNamepathType | K::Operator(_) | K::ImportKeyword
        | K::AssertsKeyword | K::JsxText(_) | K::JsxOpeningFragment | K::JsxClosingFragment => Status::Present,
        K::Optional(left, q, part) => join(t.child(*left), action(t, *q, part)),
        #[rustfmt::skip]
        K::LiteralType(i) | K::InferType(i) | K::AwaitExpression(i)
        | K::DeleteExpression(i) | K::TypeOfExpression(i) | K::TypeOfImport(i)
        | K::ThrowStatement(i) | K::ExpressionStatement(i) | K::LoopDeclarations(i)
        | K::VoidExpression(i) | K::SpreadElement(i) | K::SpreadAssignment(i)
        | K::ClassStaticBlockDeclaration(i) | K::ComputedPropertyName(i) | K::ParenthesizedExpression(i)
        | K::ParenthesizedType(i) | K::NonNullExpression(i) | K::ArrayType(i)
        | K::JsDocNullableType(i, _) | K::OptionalType(i) | K::RestType(i)
        | K::JsDocVariadicType(i)
        | K::JsDocOptionalType(i)
        | K::JsDocNonNullableType(i, _) | K::JsxClosingElement(i) | K::JsxSpreadAttribute(i)
        | K::NamespaceImport(i) | K::NamespaceExport(i) | K::HeritageBase(i)
        | K::VariableStatement(i) | K::ExportAssignment(_, i) | K::ExternalModuleReference(i)
        | K::NamespaceExportDeclaration(i) | K::SingleParameter(i) | K::Decorator(i)
        | K::TypeOperator(_, i) | K::PrefixUnaryExpression { operand: i, .. }
        | K::PostfixUnaryExpression { operand: i, .. } | K::MetaProperty { name: i, .. } => t.child(*i),
        #[rustfmt::skip]
        K::TemplateSpan(a, b) | K::TemplateLiteralTypeSpan(a, b)
        | K::WhileStatement(a, b) | K::DoStatement(a, b)
        | K::TypeAssertionExpression(a, b) | K::AsExpression(a, b)
        | K::SwitchStatement(a, b) | K::SatisfiesExpression(a, b) | K::ElementAccessExpression(a, b)
        | K::WithStatement(a, b) | K::LabeledStatement(a, b)
        | K::IndexedAccessType(a, b) | K::ImportAttribute(a, b)
        | K::TaggedTemplateExpression(a, b) | K::ImportEqualsDeclaration(a, _, b)
        | K::QualifiedName { left: a, right: b } => join(t.child(*a), t.child(*b)),
        #[rustfmt::skip]
        K::ArrayBindingPattern(xs) | K::ObjectBindingPattern(xs)
        | K::VariableDeclarationList(_, xs, _) | K::ModuleBlock(xs) | K::Block(xs, _)
        | K::HeritageClause(_, xs) | K::ImportAttributes(_, xs, _)
        | K::CaseBlock(xs) | K::DefaultClause(xs) | K::NamedImports(xs) | K::NamedExports(xs) | K::TypeLiteral(xs)
        | K::TupleType(xs) | K::IntersectionType(xs) | K::UnionType(xs) | K::JsxAttributes(xs)
        | K::ArrayLiteralExpression(xs, _) | K::ObjectLiteralExpression(xs, _) => t.items(xs),
        K::BreakStatement(i) | K::ContinueStatement(i) | K::ReturnStatement(i) => t.optional(*i),
        K::ImportDeclaration(..) | K::ExportDeclaration(..) | K::ModuleDeclaration { .. } => {
            module_status(t, &n.kind)
        }
        K::YieldExpression(a, b) => join(t.optional(*a), t.optional(*b)),
        #[rustfmt::skip]
        K::TemplateExpression(i, xs) | K::CaseClause(i, xs) | K::TemplateLiteralType(i, xs)
        | K::ExpressionWithTypeArguments(i, xs) | K::EnumDeclaration(i, xs)
        | K::CallExpression(i, xs) => join(t.child(*i), t.items(xs)),
        K::EnumMember(id, value) => join(t.child(*id), t.optional(*value)),
        K::NewExpression(i, xs) | K::TypeReference(i, xs) | K::TypeQuery(i, xs) => {
            join(t.child(*i), t.optional_items(xs))
        }
        K::ModifiedDeclaration(mods, i, _)
        | K::ModifiedTypeMember(mods, i)
        | K::ModifiedClassMember(mods, i) => join(t.items(mods), t.child(*i)),
        K::Constructor(body) => object_status(t, body),
        #[rustfmt::skip]
        K::IfStatement(..) | K::ForStatement(..) | K::ForInStatement(..)
        | K::ForOfStatement(..) | K::TryStatement(..) | K::CatchClause(..) => statement(t, &n.kind),
        K::BinaryExpression(lhs, op, rhs) => join(t.child(*lhs), join(t.child(*op), t.child(*rhs))),
        #[rustfmt::skip]
        K::JsxNamespacedName { .. } | K::PropertyAccessExpression { .. } | K::ImportClause { .. }
        | K::JsxOpeningElement(..) | K::JsxSelfClosingElement(..) | K::JsxAttribute(..)
        | K::JsxElement(..) | K::JsxFragment(..) | K::JsxExpression(..)
        | K::ImportSpecifier { .. } | K::ExportSpecifier { .. } => named(t, &n.kind),
        #[rustfmt::skip]
        K::ImportType { .. } | K::MappedType { .. } | K::NamedTupleMember { .. }
        | K::TypePredicate { .. } | K::BindingElement { .. } | K::ConditionalExpression(..)
        | K::ConditionalType(..) => compound(t, &n.kind),
        K::SimpleArrow { .. } | K::ParenArrow { .. } => arrow(t, &n.kind),
        #[rustfmt::skip]
        K::MethodSignature(..) | K::PropertySignature(..) | K::IndexSignature(..)
        | K::CallSignature(..) | K::ConstructSignature(..)
        | K::GetAccessor(..) | K::SetAccessor(..) => signature(t, &n.kind),
        #[rustfmt::skip]
        K::PropertyAssignment(..) | K::ShorthandPropertyAssignment(..) | K::ValueGetter(..)
        | K::ValueSetter(..) | K::MethodDeclaration(..) => object_member(t, &n.kind),
        K::FunctionDeclaration(fields, body) => function_status(t, fields, t.optional(*body)),
        K::FunctionExpression(_, _, fields, body) => function_status(t, fields, t.child(*body)),
        K::FunctionType { .. } | K::ConstructorType { .. } => callable(t, &n.kind),
        #[rustfmt::skip]
        K::InterfaceDeclaration(..) | K::ClassDeclaration(..) | K::ClassExpression(..)
        | K::TypeAliasDeclaration(..) | K::PropertyDeclaration { .. }
        | K::VariableDeclaration { .. } => declaration(t, &n.kind),
        #[rustfmt::skip]
        K::ThisParameter { .. } | K::Parameter { .. } | K::ModifiedParameter { .. }
        | K::TypeParameter { .. } => return parameters(t, n),
    };
    plain(all)
}

fn scan(state: &Parser, base: usize, root: NodeId) -> Status {
    let mut t = Table {
        base,
        entries: Vec::new(),
    };
    let mut i = base;
    while i < root.0 && i < state.nodes.len() {
        let row = inspect(&t, &state.nodes[i]);
        t.entries.push(row);
        i += 1;
    }
    match state.node(root) {
        Some(n) => inspect(&t, n).all,
        None => Status::Missing,
    }
}

pub(in crate::parser) fn checkpoint(state: &Parser) -> usize {
    state.nodes.len()
}

pub(in crate::parser) fn complete(state: &Parser, base: usize, root: NodeId) -> bool {
    match scan(state, base, root) {
        Status::Present => true,
        Status::Missing => false,
        Status::Earlier => matches!(scan(state, 0, root), Status::Present),
    }
}

#[cfg(test)]
mod tests {
    use super::{Status, Table, checkpoint, complete, join, name, parameter, plain};
    use crate::Mode;
    use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser};
    use crate::text::Span;
    use alloc::vec;

    fn push(s: &mut Parser, span: Span, kind: Kind) -> NodeId {
        let Ok(value) = s.push(Node {
            span,
            context: Context::root(),
            kind,
        }) else {
            panic!("expected a free arena slot");
        };
        value.id
    }

    #[test]
    fn only_reachable_holes_reject_a_parameter_name() {
        let mut s = Parser::empty(Mode::Ts);
        let missing = push(&mut s, Span { start: 1, stop: 1 }, Kind::Identifier);
        let base = checkpoint(&s);
        let span = Span { start: 1, stop: 3 };
        let good = push(&mut s, span, Kind::Identifier);
        let body = push(&mut s, span, Kind::ParenthesizedExpression(good));
        assert!(complete(&s, 0, body));
        assert!(complete(&s, base, body));
        assert!(complete(&s, checkpoint(&s), body));
        let bad = push(&mut s, span, Kind::TemplateSpan(body, missing));
        assert!(!complete(&s, base, bad));
        assert!(!complete(&s, 0, bad));
        assert!(!complete(&s, 0, NodeId(9)));
    }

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
