use std::ops::Range;

use seedbed_python::{
    Arg, Arguments, Comprehension, ExceptHandler, Expr, Keyword, MatchCase, Mod, NodeId, NodeKind,
    NodeList, OptionalNodeList, Pattern, Stmt, Tree, TypeParam, WithItem,
};

use crate::index::position;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    Body,
    TypeIgnores,
    Argtypes,
    Returns,
    Args,
    DecoratorList,
    TypeParams,
    Bases,
    Keywords,
    Value,
    Targets,
    Name,
    Target,
    Annotation,
    Iter,
    Orelse,
    Test,
    Items,
    Subject,
    Cases,
    Exc,
    Cause,
    Handlers,
    Finalbody,
    Msg,
    Names,
    Values,
    Left,
    Right,
    Operand,
    Keys,
    Elts,
    Elt,
    Generators,
    Key,
    Comparators,
    Func,
    FormatSpec,
    Slice,
    Lower,
    Upper,
    Step,
    Ifs,
    Type,
    Posonlyargs,
    Vararg,
    Kwonlyargs,
    KwDefaults,
    Kwarg,
    Defaults,
    ContextExpr,
    OptionalVars,
    Pattern,
    Guard,
    Patterns,
    Cls,
    KwdPatterns,
    Bound,
    DefaultValue,
}

impl Field {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Field::Body => "body",
            Field::TypeIgnores => "type_ignores",
            Field::Argtypes => "argtypes",
            Field::Returns => "returns",
            Field::Args => "args",
            Field::DecoratorList => "decorator_list",
            Field::TypeParams => "type_params",
            Field::Bases => "bases",
            Field::Keywords => "keywords",
            Field::Value => "value",
            Field::Targets => "targets",
            Field::Name => "name",
            Field::Target => "target",
            Field::Annotation => "annotation",
            Field::Iter => "iter",
            Field::Orelse => "orelse",
            Field::Test => "test",
            Field::Items => "items",
            Field::Subject => "subject",
            Field::Cases => "cases",
            Field::Exc => "exc",
            Field::Cause => "cause",
            Field::Handlers => "handlers",
            Field::Finalbody => "finalbody",
            Field::Msg => "msg",
            Field::Names => "names",
            Field::Values => "values",
            Field::Left => "left",
            Field::Right => "right",
            Field::Operand => "operand",
            Field::Keys => "keys",
            Field::Elts => "elts",
            Field::Elt => "elt",
            Field::Generators => "generators",
            Field::Key => "key",
            Field::Comparators => "comparators",
            Field::Func => "func",
            Field::FormatSpec => "format_spec",
            Field::Slice => "slice",
            Field::Lower => "lower",
            Field::Upper => "upper",
            Field::Step => "step",
            Field::Ifs => "ifs",
            Field::Type => "type",
            Field::Posonlyargs => "posonlyargs",
            Field::Vararg => "vararg",
            Field::Kwonlyargs => "kwonlyargs",
            Field::KwDefaults => "kw_defaults",
            Field::Kwarg => "kwarg",
            Field::Defaults => "defaults",
            Field::ContextExpr => "context_expr",
            Field::OptionalVars => "optional_vars",
            Field::Pattern => "pattern",
            Field::Guard => "guard",
            Field::Patterns => "patterns",
            Field::Cls => "cls",
            Field::KwdPatterns => "kwd_patterns",
            Field::Bound => "bound",
            Field::DefaultValue => "default_value",
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Child {
    pub(crate) field: Field,
    pub(crate) id: NodeId,
}

pub(crate) struct Children<'tree> {
    tree: &'tree Tree,
    found: Vec<Child>,
}

impl<'tree> Children<'tree> {
    pub(crate) fn new(tree: &'tree Tree) -> Self {
        Self {
            tree,
            found: Vec::new(),
        }
    }

    pub(crate) fn of(&mut self, kind: &NodeKind) -> &[Child] {
        self.found.clear();
        self.node(kind);
        &self.found
    }

    fn one(&mut self, field: Field, id: NodeId) {
        self.found.push(Child { field, id });
    }

    fn optional(&mut self, field: Field, id: Option<NodeId>) {
        self.found.extend(id.map(|id| Child { field, id }));
    }

    fn list(&mut self, field: Field, list: NodeList) {
        let ids = &self.tree.lists[span(list.start, list.len)];
        self.found
            .extend(ids.iter().map(|id| Child { field, id: *id }));
    }

    fn optional_list(&mut self, field: Field, list: OptionalNodeList) {
        let ids = &self.tree.optional_lists[span(list.start, list.len)];
        self.found
            .extend(ids.iter().flatten().map(|id| Child { field, id: *id }));
    }

    fn node(&mut self, kind: &NodeKind) {
        match kind {
            NodeKind::Mod(node) => self.mod_children(node),
            NodeKind::Stmt(node) => self.stmt_children(node),
            NodeKind::Expr(node) => self.expr_children(node),
            NodeKind::Comprehension(node) => self.comprehension_children(node),
            NodeKind::ExceptHandler(node) => self.except_handler_children(node),
            NodeKind::Arguments(node) => self.arguments_children(node),
            NodeKind::Arg(node) => self.arg_children(node),
            NodeKind::Keyword(node) => self.keyword_children(node),
            NodeKind::Alias(_) => {}
            NodeKind::WithItem(node) => self.with_item_children(node),
            NodeKind::MatchCase(node) => self.match_case_children(node),
            NodeKind::Pattern(node) => self.pattern_children(node),
            NodeKind::TypeIgnore(_) => {}
            NodeKind::TypeParam(node) => self.type_param_children(node),
        }
    }

    fn mod_children(&mut self, node: &Mod) {
        match node {
            Mod::Module { body, type_ignores } => {
                self.list(Field::Body, *body);
                self.list(Field::TypeIgnores, *type_ignores);
            }
            Mod::Interactive { body } => {
                self.list(Field::Body, *body);
            }
            Mod::Expression { body } => {
                self.one(Field::Body, *body);
            }
            Mod::FunctionType { argtypes, returns } => {
                self.list(Field::Argtypes, *argtypes);
                self.one(Field::Returns, *returns);
            }
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm per ASDL constructor")]
    fn stmt_children(&mut self, node: &Stmt) {
        match node {
            Stmt::FunctionDef {
                args,
                body,
                decorator_list,
                returns,
                type_params,
                ..
            } => {
                self.one(Field::Args, *args);
                self.list(Field::Body, *body);
                self.list(Field::DecoratorList, *decorator_list);
                self.optional(Field::Returns, *returns);
                self.list(Field::TypeParams, *type_params);
            }
            Stmt::AsyncFunctionDef {
                args,
                body,
                decorator_list,
                returns,
                type_params,
                ..
            } => {
                self.one(Field::Args, *args);
                self.list(Field::Body, *body);
                self.list(Field::DecoratorList, *decorator_list);
                self.optional(Field::Returns, *returns);
                self.list(Field::TypeParams, *type_params);
            }
            Stmt::ClassDef {
                bases,
                keywords,
                body,
                decorator_list,
                type_params,
                ..
            } => {
                self.list(Field::Bases, *bases);
                self.list(Field::Keywords, *keywords);
                self.list(Field::Body, *body);
                self.list(Field::DecoratorList, *decorator_list);
                self.list(Field::TypeParams, *type_params);
            }
            Stmt::Return { value } => {
                self.optional(Field::Value, *value);
            }
            Stmt::Delete { targets } => {
                self.list(Field::Targets, *targets);
            }
            Stmt::Assign { targets, value, .. } => {
                self.list(Field::Targets, *targets);
                self.one(Field::Value, *value);
            }
            Stmt::TypeAlias {
                name,
                type_params,
                value,
            } => {
                self.one(Field::Name, *name);
                self.list(Field::TypeParams, *type_params);
                self.one(Field::Value, *value);
            }
            Stmt::AugAssign { target, value, .. } => {
                self.one(Field::Target, *target);
                self.one(Field::Value, *value);
            }
            Stmt::AnnAssign {
                target,
                annotation,
                value,
                ..
            } => {
                self.one(Field::Target, *target);
                self.one(Field::Annotation, *annotation);
                self.optional(Field::Value, *value);
            }
            Stmt::For {
                target,
                iter,
                body,
                orelse,
                ..
            } => {
                self.one(Field::Target, *target);
                self.one(Field::Iter, *iter);
                self.list(Field::Body, *body);
                self.list(Field::Orelse, *orelse);
            }
            Stmt::AsyncFor {
                target,
                iter,
                body,
                orelse,
                ..
            } => {
                self.one(Field::Target, *target);
                self.one(Field::Iter, *iter);
                self.list(Field::Body, *body);
                self.list(Field::Orelse, *orelse);
            }
            Stmt::While { test, body, orelse } => {
                self.one(Field::Test, *test);
                self.list(Field::Body, *body);
                self.list(Field::Orelse, *orelse);
            }
            Stmt::If { test, body, orelse } => {
                self.one(Field::Test, *test);
                self.list(Field::Body, *body);
                self.list(Field::Orelse, *orelse);
            }
            Stmt::With { items, body, .. } => {
                self.list(Field::Items, *items);
                self.list(Field::Body, *body);
            }
            Stmt::AsyncWith { items, body, .. } => {
                self.list(Field::Items, *items);
                self.list(Field::Body, *body);
            }
            Stmt::Match { subject, cases } => {
                self.one(Field::Subject, *subject);
                self.list(Field::Cases, *cases);
            }
            Stmt::Raise { exc, cause } => {
                self.optional(Field::Exc, *exc);
                self.optional(Field::Cause, *cause);
            }
            Stmt::Try {
                body,
                handlers,
                orelse,
                finalbody,
            } => {
                self.list(Field::Body, *body);
                self.list(Field::Handlers, *handlers);
                self.list(Field::Orelse, *orelse);
                self.list(Field::Finalbody, *finalbody);
            }
            Stmt::TryStar {
                body,
                handlers,
                orelse,
                finalbody,
            } => {
                self.list(Field::Body, *body);
                self.list(Field::Handlers, *handlers);
                self.list(Field::Orelse, *orelse);
                self.list(Field::Finalbody, *finalbody);
            }
            Stmt::Assert { test, msg } => {
                self.one(Field::Test, *test);
                self.optional(Field::Msg, *msg);
            }
            Stmt::Import { names } => {
                self.list(Field::Names, *names);
            }
            Stmt::ImportFrom { names, .. } => {
                self.list(Field::Names, *names);
            }
            Stmt::Global { .. } => {}
            Stmt::Nonlocal { .. } => {}
            Stmt::Expr { value } => {
                self.one(Field::Value, *value);
            }
            Stmt::Pass => {}
            Stmt::Break => {}
            Stmt::Continue => {}
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm per ASDL constructor")]
    fn expr_children(&mut self, node: &Expr) {
        match node {
            Expr::BoolOp { values, .. } => {
                self.list(Field::Values, *values);
            }
            Expr::NamedExpr { target, value } => {
                self.one(Field::Target, *target);
                self.one(Field::Value, *value);
            }
            Expr::BinOp { left, right, .. } => {
                self.one(Field::Left, *left);
                self.one(Field::Right, *right);
            }
            Expr::UnaryOp { operand, .. } => {
                self.one(Field::Operand, *operand);
            }
            Expr::Lambda { args, body } => {
                self.one(Field::Args, *args);
                self.one(Field::Body, *body);
            }
            Expr::IfExp { test, body, orelse } => {
                self.one(Field::Test, *test);
                self.one(Field::Body, *body);
                self.one(Field::Orelse, *orelse);
            }
            Expr::Dict { keys, values } => {
                self.optional_list(Field::Keys, *keys);
                self.list(Field::Values, *values);
            }
            Expr::Set { elts } => {
                self.list(Field::Elts, *elts);
            }
            Expr::ListComp { elt, generators } => {
                self.one(Field::Elt, *elt);
                self.list(Field::Generators, *generators);
            }
            Expr::SetComp { elt, generators } => {
                self.one(Field::Elt, *elt);
                self.list(Field::Generators, *generators);
            }
            Expr::DictComp {
                key,
                value,
                generators,
            } => {
                self.one(Field::Key, *key);
                self.one(Field::Value, *value);
                self.list(Field::Generators, *generators);
            }
            Expr::GeneratorExp { elt, generators } => {
                self.one(Field::Elt, *elt);
                self.list(Field::Generators, *generators);
            }
            Expr::Await { value } => {
                self.one(Field::Value, *value);
            }
            Expr::Yield { value } => {
                self.optional(Field::Value, *value);
            }
            Expr::YieldFrom { value } => {
                self.one(Field::Value, *value);
            }
            Expr::Compare {
                left, comparators, ..
            } => {
                self.one(Field::Left, *left);
                self.list(Field::Comparators, *comparators);
            }
            Expr::Call {
                func,
                args,
                keywords,
            } => {
                self.one(Field::Func, *func);
                self.list(Field::Args, *args);
                self.list(Field::Keywords, *keywords);
            }
            Expr::FormattedValue {
                value, format_spec, ..
            } => {
                self.one(Field::Value, *value);
                self.optional(Field::FormatSpec, *format_spec);
            }
            Expr::Interpolation {
                value, format_spec, ..
            } => {
                self.one(Field::Value, *value);
                self.optional(Field::FormatSpec, *format_spec);
            }
            Expr::JoinedStr { values } => {
                self.list(Field::Values, *values);
            }
            Expr::TemplateStr { values } => {
                self.list(Field::Values, *values);
            }
            Expr::Constant { .. } => {}
            Expr::Attribute { value, .. } => {
                self.one(Field::Value, *value);
            }
            Expr::Subscript { value, slice, .. } => {
                self.one(Field::Value, *value);
                self.one(Field::Slice, *slice);
            }
            Expr::Starred { value, .. } => {
                self.one(Field::Value, *value);
            }
            Expr::Name { .. } => {}
            Expr::List { elts, .. } => {
                self.list(Field::Elts, *elts);
            }
            Expr::Tuple { elts, .. } => {
                self.list(Field::Elts, *elts);
            }
            Expr::Slice { lower, upper, step } => {
                self.optional(Field::Lower, *lower);
                self.optional(Field::Upper, *upper);
                self.optional(Field::Step, *step);
            }
        }
    }

    fn comprehension_children(&mut self, node: &Comprehension) {
        self.one(Field::Target, node.target);
        self.one(Field::Iter, node.iter);
        self.list(Field::Ifs, node.ifs);
    }

    fn except_handler_children(&mut self, node: &ExceptHandler) {
        match node {
            ExceptHandler::ExceptHandler { type_, body, .. } => {
                self.optional(Field::Type, *type_);
                self.list(Field::Body, *body);
            }
        }
    }

    fn arguments_children(&mut self, node: &Arguments) {
        self.list(Field::Posonlyargs, node.posonlyargs);
        self.list(Field::Args, node.args);
        self.optional(Field::Vararg, node.vararg);
        self.list(Field::Kwonlyargs, node.kwonlyargs);
        self.optional_list(Field::KwDefaults, node.kw_defaults);
        self.optional(Field::Kwarg, node.kwarg);
        self.list(Field::Defaults, node.defaults);
    }

    fn arg_children(&mut self, node: &Arg) {
        self.optional(Field::Annotation, node.annotation);
    }

    fn keyword_children(&mut self, node: &Keyword) {
        self.one(Field::Value, node.value);
    }

    fn with_item_children(&mut self, node: &WithItem) {
        self.one(Field::ContextExpr, node.context_expr);
        self.optional(Field::OptionalVars, node.optional_vars);
    }

    fn match_case_children(&mut self, node: &MatchCase) {
        self.one(Field::Pattern, node.pattern);
        self.optional(Field::Guard, node.guard);
        self.list(Field::Body, node.body);
    }

    fn pattern_children(&mut self, node: &Pattern) {
        match node {
            Pattern::MatchValue { value } => {
                self.one(Field::Value, *value);
            }
            Pattern::MatchSingleton { .. } => {}
            Pattern::MatchSequence { patterns } => {
                self.list(Field::Patterns, *patterns);
            }
            Pattern::MatchMapping { keys, patterns, .. } => {
                self.list(Field::Keys, *keys);
                self.list(Field::Patterns, *patterns);
            }
            Pattern::MatchClass {
                cls,
                patterns,
                kwd_patterns,
                ..
            } => {
                self.one(Field::Cls, *cls);
                self.list(Field::Patterns, *patterns);
                self.list(Field::KwdPatterns, *kwd_patterns);
            }
            Pattern::MatchStar { .. } => {}
            Pattern::MatchAs { pattern, .. } => {
                self.optional(Field::Pattern, *pattern);
            }
            Pattern::MatchOr { patterns } => {
                self.list(Field::Patterns, *patterns);
            }
        }
    }

    fn type_param_children(&mut self, node: &TypeParam) {
        match node {
            TypeParam::TypeVar {
                bound,
                default_value,
                ..
            } => {
                self.optional(Field::Bound, *bound);
                self.optional(Field::DefaultValue, *default_value);
            }
            TypeParam::ParamSpec { default_value, .. } => {
                self.optional(Field::DefaultValue, *default_value);
            }
            TypeParam::TypeVarTuple { default_value, .. } => {
                self.optional(Field::DefaultValue, *default_value);
            }
        }
    }
}

fn span(start: u32, len: u32) -> Range<usize> {
    let start = position(start);
    start..start + position(len)
}
