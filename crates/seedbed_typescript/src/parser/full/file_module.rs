use alloc::boxed::Box;
use alloc::vec::Vec;

use super::file::FirstElement;
use super::file_hints::{self, Hints};
use super::{Access, Items, Kind as K, Node, NodeId, ObjectBody, Parser};
use crate::scanner::name::replay_unit;
use crate::text::Span;
use crate::token::{Mode, TokenKind};

#[derive(Clone, Copy)]
enum Tag {
    Plain,
    Identifier,
    ThisName,
    MetaName,
    DeferName,
    External,
    Exportable,
    Ambient,
    DeclareWord,
    ExportWord,
}

#[derive(Clone, Copy)]
struct Flow {
    meta: Option<NodeId>,
    possible: bool,
    ts: Hints,
    tsx: Hints,
}

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "The four independent predicates come from Full.AwaitFlag and ModuleIndicator"
)]
struct Row {
    tree: Flow,
    tail: Flow,
    tag: Tag,
    active: bool,
    passes: bool,
    accepts: bool,
    explicit: bool,
}

fn empty() -> Flow {
    Flow {
        meta: None,
        possible: false,
        ts: file_hints::empty(),
        tsx: file_hints::empty(),
    }
}

fn first(a: Option<NodeId>, b: Option<NodeId>) -> Option<NodeId> {
    match a {
        Some(id) => Some(id),
        None => b,
    }
}

fn join(a: Flow, b: Flow) -> Flow {
    Flow {
        meta: first(a.meta, b.meta),
        possible: a.possible || b.possible,
        ts: file_hints::merge(a.ts, b.ts),
        tsx: file_hints::merge(a.tsx, b.tsx),
    }
}

fn imported(mut tree: Flow) -> Flow {
    tree.ts.dynamic = true;
    tree.tsx.dynamic = true;
    tree
}

fn ordinary(active: bool, tree: Flow) -> Row {
    Row {
        tree,
        tail: empty(),
        tag: Tag::Plain,
        active,
        passes: true,
        accepts: true,
        explicit: false,
    }
}

fn blocked(active: bool, mut tree: Flow) -> Row {
    tree.possible = false;
    Row {
        accepts: false,
        ..ordinary(active, tree)
    }
}

fn declaration(active: bool, tree: Flow) -> Row {
    Row {
        tag: Tag::Exportable,
        ..blocked(active, tree)
    }
}

fn direct(active: bool, tree: Flow) -> Row {
    Row {
        explicit: true,
        ..blocked(active, tree)
    }
}

fn declared(active: bool, tree: Flow) -> Row {
    Row {
        tag: Tag::Ambient,
        ..ordinary(active, tree)
    }
}

fn method(active: bool, tree: Flow, body: Option<NodeId>) -> Row {
    match body {
        Some(_) => ordinary(active, tree),
        None => blocked(active, tree),
    }
}

fn parameter(active: bool, mods: Flow, tail: Flow, accepts: bool) -> Row {
    let mut tree = join(mods, tail);
    tree.possible = accepts && tree.possible;
    Row {
        tail,
        accepts,
        ..ordinary(active, tree)
    }
}

fn token(active: bool, k: TokenKind) -> Row {
    let tag = if matches!(k, TokenKind::KwExport) {
        Tag::ExportWord
    } else if matches!(k, TokenKind::KwDeclare) {
        Tag::DeclareWord
    } else {
        Tag::Plain
    };
    Row {
        tag,
        ..ordinary(active, empty())
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Word {
    Await,
    Defer,
    Meta,
    This,
    New,
    Constructor,
}

fn width(word: Word) -> usize {
    match word {
        Word::Await | Word::Defer => 5,
        Word::Meta | Word::This => 4,
        Word::New => 3,
        Word::Constructor => 11,
    }
}

fn letter(word: Word, i: usize) -> u32 {
    match (word, i) {
        (Word::Await, 0) => 97,
        (Word::Await, 1) => 119,
        (Word::Await, 2) => 97,
        (Word::Await, 3) => 105,
        (Word::Await, 4) => 116,
        (Word::Defer, 0) => 100,
        (Word::Defer, 1 | 3) => 101,
        (Word::Defer, 2) => 102,
        (Word::Defer, 4) => 114,
        (Word::Meta, 0) => 109,
        (Word::Meta, 1) => 101,
        (Word::Meta, 2) => 116,
        (Word::Meta, 3) => 97,
        (Word::This, 0) => 116,
        (Word::This, 1) => 104,
        (Word::This, 2) => 105,
        (Word::This, 3) => 115,
        (Word::New, 0) => 110,
        (Word::New, 1) => 101,
        (Word::New, 2) => 119,
        (Word::Constructor, 0 | 7) => 99,
        (Word::Constructor, 1 | 9) => 111,
        (Word::Constructor, 2) => 110,
        (Word::Constructor, 3) => 115,
        (Word::Constructor, 4 | 8) => 116,
        (Word::Constructor, 5 | 10) => 114,
        (Word::Constructor, 6) => 117,
        (
            Word::Await | Word::Defer | Word::Meta | Word::This | Word::New | Word::Constructor,
            _,
        ) => 0,
    }
}

pub(crate) fn spells(src: &[u8], span: Span, word: Word) -> bool {
    let mut pos = span.start;
    let mut i = 0;
    while i < width(word) {
        let Some(unit) = replay_unit(src, pos, span.stop) else {
            return false;
        };
        if unit.next <= pos {
            return false;
        }
        if unit.value != letter(word, i) {
            return false;
        }
        pos = unit.next;
        i += 1;
    }
    pos == span.stop
}

fn identifier(src: &[u8], span: Span, active: bool) -> Row {
    let tag = if spells(src, span, Word::This) {
        Tag::ThisName
    } else if spells(src, span, Word::Meta) {
        Tag::MetaName
    } else if spells(src, span, Word::Defer) {
        Tag::DeferName
    } else {
        Tag::Identifier
    };
    let tree = Flow {
        possible: spells(src, span, Word::Await),
        ..empty()
    };
    Row {
        tag,
        ..ordinary(active, tree)
    }
}

fn child(row: Row) -> Flow {
    Flow {
        possible: row.passes && row.tree.possible,
        ..row.tree
    }
}

fn masked(row: Row) -> Flow {
    let is_name = matches!(
        row.tag,
        Tag::Identifier | Tag::ThisName | Tag::MetaName | Tag::DeferName
    );
    Flow {
        possible: row.passes && !is_name && row.tree.possible,
        ..row.tree
    }
}

fn hidden(row: Row) -> Flow {
    Flow {
        possible: false,
        ..row.tree
    }
}

struct Signals {
    possible: bool,
    ts: Hints,
    tsx: Hints,
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "The four independent predicates of a module row"
)]
struct Inline {
    tree: Signals,
    tail: Signals,
    tag: Tag,
    active: bool,
    passes: bool,
    accepts: bool,
    explicit: bool,
}

enum Stored {
    Inline(Inline),
    WithMeta(Box<Row>),
}

fn signals(f: Flow) -> Signals {
    Signals {
        possible: f.possible,
        ts: f.ts,
        tsx: f.tsx,
    }
}

fn flow(s: &Signals) -> Flow {
    Flow {
        meta: None,
        possible: s.possible,
        ts: s.ts,
        tsx: s.tsx,
    }
}

fn pack(r: Row) -> Stored {
    if r.tree.meta.is_some() || r.tail.meta.is_some() {
        return Stored::WithMeta(Box::new(r));
    }
    Stored::Inline(Inline {
        tree: signals(r.tree),
        tail: signals(r.tail),
        tag: r.tag,
        active: r.active,
        passes: r.passes,
        accepts: r.accepts,
        explicit: r.explicit,
    })
}

fn unpack(entry: &Stored) -> Row {
    match entry {
        Stored::WithMeta(row) => **row,
        Stored::Inline(r) => Row {
            tree: flow(&r.tree),
            tail: flow(&r.tail),
            tag: r.tag,
            active: r.active,
            passes: r.passes,
            accepts: r.accepts,
            explicit: r.explicit,
        },
    }
}

pub(super) struct Table {
    entries: Vec<Stored>,
}

impl Table {
    pub(super) fn hints(&self, id: NodeId, mode: Mode) -> Hints {
        let tree = self.get(id).tree;
        match mode {
            Mode::Ts => tree.ts,
            Mode::Tsx => tree.tsx,
        }
    }

    fn get(&self, id: NodeId) -> Row {
        if id.0 < self.entries.len() {
            unpack(&self.entries[id.0])
        } else {
            ordinary(false, empty())
        }
    }

    fn child(&self, id: NodeId) -> Flow {
        child(self.get(id))
    }

    fn name(&self, id: NodeId) -> Flow {
        masked(self.get(id))
    }

    fn body(&self, id: NodeId) -> Flow {
        hidden(self.get(id))
    }

    fn optional(&self, id: Option<NodeId>) -> Flow {
        match id {
            Some(i) => self.child(i),
            None => empty(),
        }
    }

    fn optional_name(&self, id: Option<NodeId>) -> Flow {
        match id {
            Some(i) => self.name(i),
            None => empty(),
        }
    }

    fn optional_body(&self, id: Option<NodeId>) -> Flow {
        match id {
            Some(i) => self.body(i),
            None => empty(),
        }
    }

    fn items(&self, xs: &Items) -> Flow {
        let mut i = 0;
        let mut acc = empty();
        while i < xs.values.len() {
            acc = join(acc, self.child(xs.values[i]));
            i += 1;
        }
        acc
    }

    #[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
    fn optional_items(&self, xs: &Option<Items>) -> Flow {
        match xs {
            Some(items) => self.items(items),
            None => empty(),
        }
    }

    fn has(&self, xs: &Items, declare: bool) -> bool {
        let mut i = 0;
        while i < xs.values.len() {
            let tag = self.get(xs.values[i]).tag;
            let hit = if declare {
                matches!(tag, Tag::DeclareWord)
            } else {
                matches!(tag, Tag::ExportWord)
            };
            if hit {
                return true;
            }
            i += 1;
        }
        false
    }
}

fn member(mods: Flow, mut inner: Row) -> Row {
    inner.tree.meta = first(mods.meta, inner.tree.meta);
    inner.tree.ts = file_hints::merge(mods.ts, inner.tree.ts);
    inner.tree.tsx = file_hints::merge(mods.tsx, inner.tree.tsx);
    inner.tree.possible = (inner.accepts && mods.possible) || inner.tree.possible;
    inner
}

fn modified(t: &Table, mods: &Items, inner: Row) -> Row {
    let mut row = member(t.items(mods), inner);
    let value = matches!(inner.tag, Tag::Ambient);
    if value && t.has(mods, true) {
        row.accepts = false;
        row.tree.possible = false;
    }
    if value || matches!(inner.tag, Tag::Exportable) {
        row.explicit = row.explicit || t.has(mods, false);
    }
    row
}

fn access(t: &Table, q: Option<NodeId>, part: &Access) -> Flow {
    let tail = match part {
        Access::Call(types, args) => join(t.optional_items(types), t.items(args)),
        Access::Tagged(types, tag) => join(t.optional_items(types), t.child(*tag)),
        Access::Property(name) => t.name(*name),
        Access::Element(index) => t.child(*index),
        Access::NonNull => return empty(),
    };
    join(t.optional(q), tail)
}

fn method_tail(t: &Table, body: &ObjectBody) -> Flow {
    let result = join(t.optional(body.result), t.optional_body(body.body));
    join(
        t.optional_items(&body.types),
        join(t.items(&body.parameters), result),
    )
}

fn function_tail(t: &Table, fields: &super::FunctionFields, body: Flow) -> Flow {
    let result = join(t.optional(fields.result), body);
    let params = join(t.items(&fields.parameters), result);
    join(
        t.optional_name(fields.name),
        join(t.optional_items(&fields.types), params),
    )
}

fn meta_property(src: &[u8], n: &Node, id: NodeId, keyword: TokenKind, name: Row) -> Row {
    let mut root = empty();
    if keyword == TokenKind::KwImport {
        if matches!(name.tag, Tag::MetaName) {
            root.meta = Some(id);
        }
        if matches!(name.tag, Tag::DeferName) {
            root.ts.dynamic = file_hints::defer(src, Mode::Ts, n.span.stop);
            root.tsx.dynamic = file_hints::defer(src, Mode::Tsx, n.span.stop);
        } else {
            root.ts.import_meta = true;
            root.tsx.import_meta = true;
        }
    }
    ordinary(n.context.await_context, join(root, child(name)))
}

fn binding(t: &Table, src: &[u8], n: &Node) -> Row {
    let active = n.context.await_context;
    if let K::SingleParameter(i) = n.kind {
        let name = t.get(i);
        return parameter(
            active,
            empty(),
            masked(name),
            !matches!(name.tag, Tag::ThisName),
        );
    }
    if let K::ThisParameter { name_stop, ty } = n.kind {
        let span = Span {
            start: n.span.start,
            stop: name_stop,
        };
        return parameter(
            active,
            empty(),
            t.optional(ty),
            !spells(src, span, Word::This),
        );
    }
    if let K::JsDocParameter(name, ty) = n.kind {
        let accepts = match name {
            Some(id) => !matches!(t.get(id).tag, Tag::ThisName),
            None => true,
        };
        return parameter(
            active,
            empty(),
            join(t.optional_name(name), t.child(ty)),
            accepts,
        );
    }
    if let K::ModifiedParameter { modifiers, value } = &n.kind {
        let inner = t.get(*value);
        return parameter(active, t.items(modifiers), inner.tail, inner.accepts);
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
        let value = join(t.optional(*ty), t.optional(*init));
        let suffix = join(t.optional(*question), value);
        let name = t.get(*name);
        let tail = join(t.optional(*dots), join(masked(name), suffix));
        return parameter(
            active,
            t.optional_items(modifiers),
            tail,
            !matches!(name.tag, Tag::ThisName),
        );
    }
    ordinary(active, empty())
}

fn boundary(active: bool, tree: Flow) -> Row {
    Row {
        passes: false,
        ..ordinary(active, tree)
    }
}

fn signature(t: &Table, kind: &K) -> Flow {
    if let K::JsDocFunctionType(items, result) | K::IndexSignature(items, result) = kind {
        return join(t.items(items), t.optional(*result));
    }
    if let K::CallSignature(types, ps, result) | K::ConstructSignature(types, ps, result) = kind {
        let tail = join(t.items(ps), t.optional(*result));
        return join(t.optional_items(types), tail);
    }
    if let K::FunctionType {
        type_parameters,
        parameters,
        result,
    } = kind
    {
        let tail = join(t.items(parameters), t.child(*result));
        return join(t.optional_items(type_parameters), tail);
    }
    if let K::ConstructorType {
        modifier,
        type_parameters,
        parameters,
        result,
        ..
    } = kind
    {
        let tail = join(t.items(parameters), t.child(*result));
        return join(
            t.optional(*modifier),
            join(t.optional_items(type_parameters), tail),
        );
    }
    if let K::MethodSignature(key, question, types, ps, result) = kind {
        let tail = join(
            t.optional_items(types),
            join(t.items(ps), t.optional(*result)),
        );
        return join(t.child(*key), join(t.optional(*question), tail));
    }
    if let K::PropertySignature(key, question, ty, init) = kind {
        let tail = join(t.optional(*ty), t.optional(*init));
        return join(t.child(*key), join(t.optional(*question), tail));
    }
    empty()
}

fn typed_children(t: &Table, kind: &K) -> Flow {
    if let K::ImportType {
        argument,
        attributes,
        qualifier,
        arguments,
    } = kind
    {
        let tail = join(t.optional(*qualifier), t.optional_items(arguments));
        return join(t.child(*argument), join(t.optional(*attributes), tail));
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
        let value = join(t.optional(*ty), t.items(members));
        let tail = join(t.optional(*name), join(t.optional(*question), value));
        return join(t.optional(*readonly), join(t.child(*parameter), tail));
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
    if let K::TypeReference(id, args) | K::TypeQuery(id, args) = kind {
        return join(t.child(*id), t.optional_items(args));
    }
    if let K::TemplateLiteralType(head, spans) = kind {
        return join(t.child(*head), t.items(spans));
    }
    if let K::TemplateLiteralTypeSpan(a, b) | K::IndexedAccessType(a, b) = kind {
        return join(t.child(*a), t.child(*b));
    }
    if let K::NamedTupleMember {
        dots,
        name,
        question,
        ty,
    } = kind
    {
        let tail = join(t.optional(*question), t.child(*ty));
        return join(t.optional(*dots), join(t.child(*name), tail));
    }
    if let K::ConditionalType(test, bound, yes, no) = kind {
        let tail = join(t.child(*yes), t.child(*no));
        return join(t.child(*test), join(t.child(*bound), tail));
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
    if let K::ImportClause {
        name,
        named_bindings,
        ..
    } = kind
    {
        return join(t.optional(*name), t.optional(*named_bindings));
    }
    if let K::TypeParameter {
        modifiers,
        name,
        constraint,
        default_type,
        expression,
    } = kind
    {
        let last = join(t.optional(*default_type), t.optional(*expression));
        let tail = join(t.child(*name), join(t.optional(*constraint), last));
        return join(t.optional_items(modifiers), tail);
    }
    signature(t, kind)
}

fn module_row(t: &Table, kind: &K, active: bool) -> Row {
    if let K::EnumDeclaration(id, members) = kind {
        return declaration(active, join(t.child(*id), t.items(members)));
    }
    if let K::TypeAliasDeclaration(id, types, ty) = kind {
        let tail = join(t.optional_items(types), t.child(*ty));
        return declaration(active, join(t.child(*id), tail));
    }
    if let K::VariableStatement(list) = kind {
        return declared(active, t.child(*list));
    }
    if let K::InterfaceDeclaration(id, ts, cs, ms) = kind {
        let tail = join(t.optional_items(cs), t.items(ms));
        return declaration(active, join(t.child(*id), join(t.optional_items(ts), tail)));
    }
    if let K::ClassDeclaration(id, ts, cs, ms) = kind {
        let tail = join(t.optional_items(cs), t.items(ms));
        return declared(
            active,
            join(t.optional_name(*id), join(t.optional_items(ts), tail)),
        );
    }
    if let K::ExportAssignment(_, value) = kind {
        return direct(active, t.child(*value));
    }
    if let K::ExportDeclaration(_, clause, source, attrs) = kind {
        let tail = join(t.optional(*source), t.optional(*attrs));
        return direct(active, join(t.optional(*clause), tail));
    }
    if let K::ExternalModuleReference(i) = kind {
        return Row {
            tag: Tag::External,
            ..blocked(active, t.child(*i))
        };
    }
    if let K::ImportDeclaration(clause, source, attrs) = kind {
        let tail = join(t.child(*source), t.optional(*attrs));
        return direct(active, join(t.optional(*clause), tail));
    }
    if let K::ImportEqualsDeclaration(i, _, target) = kind {
        let dest = t.get(*target);
        let both = join(t.child(*i), child(dest));
        return Row {
            explicit: matches!(dest.tag, Tag::External),
            ..declaration(active, both)
        };
    }
    if let K::ModifiedDeclaration(ms, i, _) = kind {
        return modified(t, ms, t.get(*i));
    }
    if let K::ModuleDeclaration { name, body, .. } = kind {
        return declaration(active, join(t.child(*name), t.optional(*body)));
    }
    ordinary(active, empty())
}

fn parts(t: &Table, kind: &K, active: bool) -> Row {
    if let K::IfStatement(test, yes, no) = kind {
        return ordinary(
            active,
            join(t.child(*test), join(t.child(*yes), t.optional(*no))),
        );
    }
    if let K::ForStatement(init, test, step, body) = kind {
        let tail = join(t.optional(*step), t.child(*body));
        return ordinary(
            active,
            join(t.optional(*init), join(t.optional(*test), tail)),
        );
    }
    if let K::ForInStatement(a, b, c)
    | K::ForOfStatement(_, a, b, c)
    | K::BinaryExpression(a, b, c) = kind
    {
        return ordinary(active, join(t.child(*a), join(t.child(*b), t.child(*c))));
    }
    if let K::TryStatement(body, caught, last) = kind {
        return ordinary(
            active,
            join(t.child(*body), join(t.optional(*caught), t.optional(*last))),
        );
    }
    if let K::ConditionalExpression(test, question, yes, colon, no) = kind {
        let tail = join(t.child(*yes), join(t.child(*colon), t.child(*no)));
        return ordinary(active, join(t.child(*test), join(t.child(*question), tail)));
    }
    if let K::VariableDeclaration {
        name,
        bang,
        ty,
        init,
    }
    | K::PropertyDeclaration {
        name,
        bang,
        ty,
        init,
        ..
    } = kind
    {
        let tail = join(t.optional(*ty), t.optional(*init));
        return ordinary(active, join(t.name(*name), join(t.optional(*bang), tail)));
    }
    if let K::BindingElement {
        dot_dot_dot_token,
        property_name,
        name,
        initializer,
    } = kind
    {
        let tail = join(t.name(*name), t.optional(*initializer));
        let named = join(t.optional_name(*property_name), tail);
        return ordinary(active, join(t.optional(*dot_dot_dot_token), named));
    }
    if let K::ClassExpression(mods, id, ts, cs, ms) = kind {
        let tail = join(
            t.optional_items(ts),
            join(t.optional_items(cs), t.items(ms)),
        );
        return ordinary(
            active,
            join(t.optional_items(mods), join(t.optional_name(*id), tail)),
        );
    }
    if let K::JsxElement(open, children, close) | K::JsxFragment(open, children, close) = kind {
        return ordinary(
            active,
            join(t.child(*open), join(t.items(children), t.child(*close))),
        );
    }
    if let K::JsxOpeningElement(tag, types, attrs) | K::JsxSelfClosingElement(tag, types, attrs) =
        kind
    {
        let tail = join(t.optional_items(types), t.child(*attrs));
        return ordinary(active, join(t.child(*tag), tail));
    }
    ordinary(active, empty())
}

fn function_row(t: &Table, kind: &K, active: bool) -> Row {
    if let K::SimpleArrow {
        modifier,
        parameter,
        marker,
        body,
        ..
    } = kind
    {
        let tail = join(t.child(*parameter), join(t.child(*marker), t.body(*body)));
        return boundary(active, join(t.optional(*modifier), tail));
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
        let tail = join(t.optional(*result), join(t.child(*marker), t.body(*body)));
        let head = join(
            t.optional_items(type_parameters),
            join(t.items(parameters), tail),
        );
        return boundary(active, join(t.optional(*modifier), head));
    }
    if let K::GetAccessor(key, ts, ps, ret, body) | K::SetAccessor(key, ts, ps, ret, body) = kind {
        let result = join(t.optional(*ret), t.optional_body(*body));
        let tail = join(t.optional_items(ts), join(t.items(ps), result));
        return method(active, join(t.name(*key), tail), *body);
    }
    if let K::FunctionDeclaration(fields, body) = kind {
        let tree = function_tail(t, fields, t.optional_body(*body));
        return Row {
            tag: Tag::Ambient,
            passes: false,
            ..method(active, tree, *body)
        };
    }
    if let K::FunctionExpression(_, _, fields, body) = kind {
        return boundary(active, function_tail(t, fields, t.body(*body)));
    }
    if let K::PropertyAssignment(ms, key, value) = kind {
        let tail = join(t.name(key.name), t.child(*value));
        return ordinary(active, join(t.optional_items(ms), tail));
    }
    if let K::ShorthandPropertyAssignment(ms, key, _, value) = kind {
        let tail = join(t.name(key.name), t.optional(*value));
        return ordinary(active, join(t.optional_items(ms), tail));
    }
    if let K::ValueGetter(ms, key, body) | K::ValueSetter(ms, key, body) = kind {
        let fields = join(t.name(*key), method_tail(t, body));
        return method(active, join(t.optional_items(ms), fields), body.body);
    }
    if let K::MethodDeclaration(ms, _, key, body) = kind {
        let fields = join(t.name(key.name), method_tail(t, body));
        return method(active, join(t.optional_items(ms), fields), body.body);
    }
    if let K::Constructor(body) = kind {
        return Row {
            passes: false,
            ..method(active, method_tail(t, body), body.body)
        };
    }
    ordinary(active, empty())
}

#[rustfmt::skip]
fn inspect(src: &[u8], t: &Table, id: NodeId, n: &Node) -> Row {
    let active = n.context.await_context;
    match &n.kind {
        K::Identifier => identifier(src, n.span, active),
        K::ImportKeyword => ordinary(active, imported(empty())),
        K::PrivateIdentifier | K::ThisKeyword | K::IntrinsicKeyword | K::ThisType
        | K::AssertsKeyword | K::AsyncKeyword | K::KeywordType(_) | K::SuperKeyword
        | K::NullKeyword | K::TrueKeyword | K::FalseKeyword | K::NoSubstitutionTemplateLiteral
        | K::TemplateHead | K::TemplateMiddle | K::TemplateTail | K::NumericLiteral
        | K::BigIntLiteral | K::StringLiteral { .. } | K::RegularExpressionLiteral
        | K::EmptyStatement | K::DebuggerStatement | K::EqualsGreaterThanToken
        | K::SemicolonClassElement | K::OmittedExpression | K::DotDotDotToken | K::ExclamationToken
        | K::QuestionToken | K::ColonToken | K::ReadonlyKeyword | K::PlusToken | K::MinusToken
        | K::JsDocAllType | K::JsDocUnknownType | K::JsDocNamepathType | K::Operator(_)
        | K::JsxOpeningFragment | K::JsxClosingFragment | K::QuestionDotToken
        | K::JsxText(_) => ordinary(active, empty()),
        K::ImportAttribute(a, b) | K::TemplateSpan(a, b) | K::TypeAssertionExpression(a, b)
        | K::WithStatement(a, b) | K::LabeledStatement(a, b) | K::WhileStatement(a, b)
        | K::DoStatement(a, b) | K::SwitchStatement(a, b) | K::AsExpression(a, b)
        | K::SatisfiesExpression(a, b) | K::JsxNamespacedName { namespace: a, name: b }
        | K::ElementAccessExpression(a, b) | K::TaggedTemplateExpression(a, b) => {
            ordinary(active, join(t.child(*a), t.child(*b)))
        }
        K::ImportAttributes(_, a, _) | K::CaseBlock(a) | K::DefaultClause(a) | K::Block(a, _)
        | K::ArrayLiteralExpression(a, _) | K::ObjectLiteralExpression(a, _)
        | K::ArrayBindingPattern(a) | K::ObjectBindingPattern(a)
        | K::VariableDeclarationList(_, a, _) | K::HeritageClause(_, a) | K::JsxAttributes(a)
        | K::ModuleBlock(a) => ordinary(active, t.items(a)),
        K::ImportType { .. } => blocked(active, imported(typed_children(t, &n.kind))),
        K::MappedType { .. } | K::TypePredicate { .. }
        | K::JsDocFunctionType(..) | K::TypeReference(..) | K::TypeQuery(..)
        | K::TemplateLiteralType(..) | K::TemplateLiteralTypeSpan(..) | K::IndexedAccessType(..)
        | K::NamedTupleMember { .. } | K::ConditionalType(..) | K::IndexSignature(..)
        | K::CallSignature(..) | K::ConstructSignature(..) | K::FunctionType { .. }
        | K::ConstructorType { .. } | K::MethodSignature(..) | K::PropertySignature(..)
        | K::ImportSpecifier { .. } | K::ExportSpecifier { .. } | K::ImportClause { .. }
        | K::TypeParameter { .. } => blocked(active, typed_children(t, &n.kind)),
        K::TypeOfImport(a) | K::TypeOperator(_, a) | K::LiteralType(a) | K::ArrayType(a)
        | K::JsDocVariadicType(a) | K::JsDocOptionalType(a)
        | K::JsDocNullableType(a, _) | K::OptionalType(a) | K::RestType(a)
        | K::JsDocNonNullableType(a, _) | K::InferType(a) | K::ParenthesizedType(a)
        | K::NamespaceImport(a) | K::NamespaceExport(a)
        | K::NamespaceExportDeclaration(a) => blocked(active, t.child(*a)),
        K::MissingTypeReference | K::JsDocFunctionReference => blocked(active, empty()),
        K::EnumDeclaration(..) | K::TypeAliasDeclaration(..) | K::VariableStatement(..)
        | K::InterfaceDeclaration(..) | K::ClassDeclaration(..) | K::ExportAssignment(..)
        | K::ExportDeclaration(..) | K::ExternalModuleReference(..) | K::ImportDeclaration(..)
        | K::ImportEqualsDeclaration(..) | K::ModifiedDeclaration(..)
        | K::ModuleDeclaration { .. } => module_row(t, &n.kind, active),
        K::EnumMember(a, b)
        | K::JsxAttribute(a, b) => ordinary(active, join(t.child(*a), t.optional(*b))),
        K::Modifier(key) => token(active, *key),
        K::TemplateExpression(a, b) | K::CaseClause(a, b)
        | K::ExpressionWithTypeArguments(a, b) | K::CallExpression(a, b) => {
            ordinary(active, join(t.child(*a), t.items(b)))
        }
        K::PrefixUnaryExpression { operand: a, .. } | K::PostfixUnaryExpression { operand: a, .. }
        | K::AwaitExpression(a) | K::DeleteExpression(a) | K::TypeOfExpression(a)
        | K::VoidExpression(a) | K::ThrowStatement(a) | K::ExpressionStatement(a)
        | K::SpreadElement(a) | K::SpreadAssignment(a) | K::ComputedPropertyName(a)
        | K::ParenthesizedExpression(a) | K::NonNullExpression(a) | K::HeritageBase(a)
        | K::JsxClosingElement(a) | K::Decorator(a) | K::ClassStaticBlockDeclaration(a)
        | K::JsxSpreadAttribute(a) => ordinary(active, t.child(*a)),
        K::ReturnStatement(a) | K::BreakStatement(a) | K::ContinueStatement(a) => {
            ordinary(active, t.optional(*a))
        }
        K::IfStatement(..) | K::ForStatement(..) | K::ForInStatement(..) | K::ForOfStatement(..)
        | K::TryStatement(..) | K::BinaryExpression(..) | K::ConditionalExpression(..)
        | K::VariableDeclaration { .. } | K::BindingElement { .. } | K::ClassExpression(..)
        | K::JsxElement(..) | K::JsxFragment(..) | K::JsxOpeningElement(..)
        | K::JsxSelfClosingElement(..) | K::PropertyDeclaration { .. } => parts(t, &n.kind, active),
        K::CatchClause(a, b) => ordinary(active, join(t.optional(*a), t.child(*b))),
        K::YieldExpression(a, b)
        | K::JsxExpression(a, b) => ordinary(active, join(t.optional(*a), t.optional(*b))),
        K::SimpleArrow { .. } | K::ParenArrow { .. } | K::GetAccessor(..) | K::SetAccessor(..)
        | K::FunctionDeclaration(..) | K::FunctionExpression(..) | K::PropertyAssignment(..)
        | K::ShorthandPropertyAssignment(..) | K::ValueGetter(..) | K::ValueSetter(..)
        | K::MethodDeclaration(..) | K::Constructor(..) => function_row(t, &n.kind, active),
        K::TupleType(a) | K::IntersectionType(a) | K::UnionType(a) | K::TypeLiteral(a)
        | K::NamedImports(a) | K::NamedExports(a) => blocked(active, t.items(a)),
        K::LoopDeclarations(a) => t.get(*a),
        K::MetaProperty { keyword, name } => meta_property(src, n, id, *keyword, t.get(*name)),
        K::QualifiedName { left: a, right: b }
        | K::PropertyAccessExpression { expression: a, name: b } => {
            ordinary(active, join(t.child(*a), t.name(*b)))
        }
        K::Optional(a, q, part) => ordinary(active, join(t.child(*a), access(t, *q, part))),
        K::NewExpression(a, b) => ordinary(active, join(t.child(*a), t.optional_items(b))),
        K::SingleParameter(..) | K::ThisParameter { .. } | K::Parameter { .. }
        | K::JsDocParameter(..)
        | K::ModifiedParameter { .. } => binding(t, src, n),
        K::ModifiedTypeMember(ms, i)
        | K::ModifiedClassMember(ms, i) => member(t.items(ms), t.get(*i)),
    }
}

pub(super) fn scan(src: &[u8], state: &Parser) -> Table {
    let mut t = Table {
        entries: Vec::with_capacity(state.nodes.len()),
    };
    let mut i = 0;
    while i < state.nodes.len() {
        let row = inspect(src, &t, NodeId(i), &state.nodes[i]);
        t.entries.push(pack(row));
        i += 1;
    }
    t
}

pub struct Selection {
    pub indicator: Option<NodeId>,
    pub possible: bool,
    pub candidates: Vec<bool>,
}

struct Accumulator {
    direct: Option<NodeId>,
    meta: Option<NodeId>,
    possible: bool,
    candidates: Vec<bool>,
}

fn append(mut a: Accumulator, t: &Table, entry: &FirstElement) -> Accumulator {
    let row = t.get(entry.item.id);
    let direct = if row.explicit {
        Some(entry.item.id)
    } else {
        None
    };
    a.direct = first(a.direct, direct);
    a.meta = first(a.meta, row.tree.meta);
    let retry = entry.diagnostic.is_some();
    a.possible = a.possible || retry || (row.passes && row.tree.possible);
    a.candidates
        .push(retry || (row.tree.possible && !row.active));
    a
}

fn choose(t: &Table, items: &[FirstElement]) -> Accumulator {
    let mut a = Accumulator {
        direct: None,
        meta: None,
        possible: false,
        candidates: Vec::new(),
    };
    let mut i = 0;
    while i < items.len() {
        a = append(a, t, &items[i]);
        i += 1;
    }
    a
}

#[must_use]
pub fn select(src: &[u8], state: &Parser, items: &[FirstElement]) -> Selection {
    let t = scan(src, state);
    let a = choose(&t, items);
    Selection {
        indicator: first(a.direct, a.meta),
        possible: a.possible,
        candidates: a.candidates,
    }
}

fn roots(t: &Table, statements: &Items) -> Option<NodeId> {
    let mut i = 0;
    let mut prior = None;
    while i < statements.values.len() {
        let id = statements.values[i];
        let row = t.get(id);
        if row.explicit {
            return Some(id);
        }
        prior = first(prior, row.tree.meta);
        i += 1;
    }
    prior
}

#[must_use]
pub fn indicator(src: &[u8], state: &Parser, statements: &Items) -> Option<NodeId> {
    let t = scan(src, state);
    roots(&t, statements)
}

#[derive(Clone, Copy)]
pub enum Indicator {
    Explicit,
    ImportMeta,
    Script,
}

fn classify(t: &Table, id: Option<NodeId>) -> Indicator {
    let Some(id) = id else {
        return Indicator::Script;
    };
    if t.get(id).explicit {
        Indicator::Explicit
    } else {
        Indicator::ImportMeta
    }
}

#[must_use]
pub fn parse_external_module_indicator(
    src: &[u8],
    selected: &super::file_reparse::Selected,
) -> (Indicator, Option<NodeId>) {
    let t = scan(src, &selected.state);
    from_table(&t, selected)
}

pub(super) fn from_table(
    t: &Table,
    selected: &super::file_reparse::Selected,
) -> (Indicator, Option<NodeId>) {
    let id = roots(t, &selected.statements);
    (classify(t, id), id)
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/file_module_tests.rs"]
mod tests;
