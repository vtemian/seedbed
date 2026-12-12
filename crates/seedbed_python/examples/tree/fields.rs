use seedbed_python::{
    BoolOperator, CmpOperator, ExceptHandler, Expr, ExprContext, Mod, NodeKind, Operator, Pattern,
    Stmt, TypeIgnore, TypeParam, UnaryOperator,
};

use crate::{Field, Value, field};

pub(crate) fn expr_context_name(value: ExprContext) -> &'static str {
    match value {
        ExprContext::Load => "Load",
        ExprContext::Store => "Store",
        ExprContext::Del => "Del",
    }
}

pub(crate) fn bool_operator_name(value: BoolOperator) -> &'static str {
    match value {
        BoolOperator::And => "And",
        BoolOperator::Or => "Or",
    }
}

pub(crate) fn operator_name(value: Operator) -> &'static str {
    match value {
        Operator::Add => "Add",
        Operator::Sub => "Sub",
        Operator::Mult => "Mult",
        Operator::MatMult => "MatMult",
        Operator::Div => "Div",
        Operator::Mod => "Mod",
        Operator::Pow => "Pow",
        Operator::LShift => "LShift",
        Operator::RShift => "RShift",
        Operator::BitOr => "BitOr",
        Operator::BitXor => "BitXor",
        Operator::BitAnd => "BitAnd",
        Operator::FloorDiv => "FloorDiv",
    }
}

pub(crate) fn unary_operator_name(value: UnaryOperator) -> &'static str {
    match value {
        UnaryOperator::Invert => "Invert",
        UnaryOperator::Not => "Not",
        UnaryOperator::UAdd => "UAdd",
        UnaryOperator::USub => "USub",
    }
}

pub(crate) fn cmp_operator_name(value: CmpOperator) -> &'static str {
    match value {
        CmpOperator::Eq => "Eq",
        CmpOperator::NotEq => "NotEq",
        CmpOperator::Lt => "Lt",
        CmpOperator::LtE => "LtE",
        CmpOperator::Gt => "Gt",
        CmpOperator::GtE => "GtE",
        CmpOperator::Is => "Is",
        CmpOperator::IsNot => "IsNot",
        CmpOperator::In => "In",
        CmpOperator::NotIn => "NotIn",
    }
}

fn mod_fields(kind: &Mod) -> (&'static str, Vec<Field>) {
    match kind {
        Mod::Module { body, type_ignores } => (
            "Module",
            vec![
                field("body", Value::Nodes(*body)),
                field("type_ignores", Value::Nodes(*type_ignores)),
            ],
        ),
        Mod::Interactive { body } => ("Interactive", vec![field("body", Value::Nodes(*body))]),
        Mod::Expression { body } => ("Expression", vec![field("body", Value::Node(*body))]),
        Mod::FunctionType { argtypes, returns } => (
            "FunctionType",
            vec![
                field("argtypes", Value::Nodes(*argtypes)),
                field("returns", Value::Node(*returns)),
            ],
        ),
    }
}

#[expect(clippy::too_many_lines, reason = "one arm per ASDL constructor")]
fn stmt_fields(kind: &Stmt) -> (&'static str, Vec<Field>) {
    match kind {
        Stmt::FunctionDef {
            name,
            args,
            body,
            decorator_list,
            returns,
            type_comment,
            type_params,
        } => (
            "FunctionDef",
            vec![
                field("name", Value::Identifier(*name)),
                field("args", Value::Node(*args)),
                field("body", Value::Nodes(*body)),
                field("decorator_list", Value::Nodes(*decorator_list)),
                field("returns", Value::OptionalNode(*returns)),
                field("type_comment", Value::OptionalString(*type_comment)),
                field("type_params", Value::Nodes(*type_params)),
            ],
        ),
        Stmt::AsyncFunctionDef {
            name,
            args,
            body,
            decorator_list,
            returns,
            type_comment,
            type_params,
        } => (
            "AsyncFunctionDef",
            vec![
                field("name", Value::Identifier(*name)),
                field("args", Value::Node(*args)),
                field("body", Value::Nodes(*body)),
                field("decorator_list", Value::Nodes(*decorator_list)),
                field("returns", Value::OptionalNode(*returns)),
                field("type_comment", Value::OptionalString(*type_comment)),
                field("type_params", Value::Nodes(*type_params)),
            ],
        ),
        Stmt::ClassDef {
            name,
            bases,
            keywords,
            body,
            decorator_list,
            type_params,
        } => (
            "ClassDef",
            vec![
                field("name", Value::Identifier(*name)),
                field("bases", Value::Nodes(*bases)),
                field("keywords", Value::Nodes(*keywords)),
                field("body", Value::Nodes(*body)),
                field("decorator_list", Value::Nodes(*decorator_list)),
                field("type_params", Value::Nodes(*type_params)),
            ],
        ),
        Stmt::Return { value } => ("Return", vec![field("value", Value::OptionalNode(*value))]),
        Stmt::Delete { targets } => ("Delete", vec![field("targets", Value::Nodes(*targets))]),
        Stmt::Assign {
            targets,
            value,
            type_comment,
        } => (
            "Assign",
            vec![
                field("targets", Value::Nodes(*targets)),
                field("value", Value::Node(*value)),
                field("type_comment", Value::OptionalString(*type_comment)),
            ],
        ),
        Stmt::TypeAlias {
            name,
            type_params,
            value,
        } => (
            "TypeAlias",
            vec![
                field("name", Value::Node(*name)),
                field("type_params", Value::Nodes(*type_params)),
                field("value", Value::Node(*value)),
            ],
        ),
        Stmt::AugAssign { target, op, value } => (
            "AugAssign",
            vec![
                field("target", Value::Node(*target)),
                field("op", Value::Enum(operator_name(*op))),
                field("value", Value::Node(*value)),
            ],
        ),
        Stmt::AnnAssign {
            target,
            annotation,
            value,
            simple,
        } => (
            "AnnAssign",
            vec![
                field("target", Value::Node(*target)),
                field("annotation", Value::Node(*annotation)),
                field("value", Value::OptionalNode(*value)),
                field("simple", Value::Int(*simple)),
            ],
        ),
        Stmt::For {
            target,
            iter,
            body,
            orelse,
            type_comment,
        } => (
            "For",
            vec![
                field("target", Value::Node(*target)),
                field("iter", Value::Node(*iter)),
                field("body", Value::Nodes(*body)),
                field("orelse", Value::Nodes(*orelse)),
                field("type_comment", Value::OptionalString(*type_comment)),
            ],
        ),
        Stmt::AsyncFor {
            target,
            iter,
            body,
            orelse,
            type_comment,
        } => (
            "AsyncFor",
            vec![
                field("target", Value::Node(*target)),
                field("iter", Value::Node(*iter)),
                field("body", Value::Nodes(*body)),
                field("orelse", Value::Nodes(*orelse)),
                field("type_comment", Value::OptionalString(*type_comment)),
            ],
        ),
        Stmt::While { test, body, orelse } => (
            "While",
            vec![
                field("test", Value::Node(*test)),
                field("body", Value::Nodes(*body)),
                field("orelse", Value::Nodes(*orelse)),
            ],
        ),
        Stmt::If { test, body, orelse } => (
            "If",
            vec![
                field("test", Value::Node(*test)),
                field("body", Value::Nodes(*body)),
                field("orelse", Value::Nodes(*orelse)),
            ],
        ),
        Stmt::With {
            items,
            body,
            type_comment,
        } => (
            "With",
            vec![
                field("items", Value::Nodes(*items)),
                field("body", Value::Nodes(*body)),
                field("type_comment", Value::OptionalString(*type_comment)),
            ],
        ),
        Stmt::AsyncWith {
            items,
            body,
            type_comment,
        } => (
            "AsyncWith",
            vec![
                field("items", Value::Nodes(*items)),
                field("body", Value::Nodes(*body)),
                field("type_comment", Value::OptionalString(*type_comment)),
            ],
        ),
        Stmt::Match { subject, cases } => (
            "Match",
            vec![
                field("subject", Value::Node(*subject)),
                field("cases", Value::Nodes(*cases)),
            ],
        ),
        Stmt::Raise { exc, cause } => (
            "Raise",
            vec![
                field("exc", Value::OptionalNode(*exc)),
                field("cause", Value::OptionalNode(*cause)),
            ],
        ),
        Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        } => (
            "Try",
            vec![
                field("body", Value::Nodes(*body)),
                field("handlers", Value::Nodes(*handlers)),
                field("orelse", Value::Nodes(*orelse)),
                field("finalbody", Value::Nodes(*finalbody)),
            ],
        ),
        Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        } => (
            "TryStar",
            vec![
                field("body", Value::Nodes(*body)),
                field("handlers", Value::Nodes(*handlers)),
                field("orelse", Value::Nodes(*orelse)),
                field("finalbody", Value::Nodes(*finalbody)),
            ],
        ),
        Stmt::Assert { test, msg } => (
            "Assert",
            vec![
                field("test", Value::Node(*test)),
                field("msg", Value::OptionalNode(*msg)),
            ],
        ),
        Stmt::Import { names } => ("Import", vec![field("names", Value::Nodes(*names))]),
        Stmt::ImportFrom {
            module,
            names,
            level,
        } => (
            "ImportFrom",
            vec![
                field("module", Value::OptionalIdentifier(*module)),
                field("names", Value::Nodes(*names)),
                field("level", Value::OptionalInt(*level)),
            ],
        ),
        Stmt::Global { names } => ("Global", vec![field("names", Value::Identifiers(*names))]),
        Stmt::Nonlocal { names } => ("Nonlocal", vec![field("names", Value::Identifiers(*names))]),
        Stmt::Expr { value } => ("Expr", vec![field("value", Value::Node(*value))]),
        Stmt::Pass => ("Pass", Vec::new()),
        Stmt::Break => ("Break", Vec::new()),
        Stmt::Continue => ("Continue", Vec::new()),
    }
}

#[expect(clippy::too_many_lines, reason = "one arm per ASDL constructor")]
fn expr_fields(kind: &Expr) -> (&'static str, Vec<Field>) {
    match kind {
        Expr::BoolOp { op, values } => (
            "BoolOp",
            vec![
                field("op", Value::Enum(bool_operator_name(*op))),
                field("values", Value::Nodes(*values)),
            ],
        ),
        Expr::NamedExpr { target, value } => (
            "NamedExpr",
            vec![
                field("target", Value::Node(*target)),
                field("value", Value::Node(*value)),
            ],
        ),
        Expr::BinOp { left, op, right } => (
            "BinOp",
            vec![
                field("left", Value::Node(*left)),
                field("op", Value::Enum(operator_name(*op))),
                field("right", Value::Node(*right)),
            ],
        ),
        Expr::UnaryOp { op, operand } => (
            "UnaryOp",
            vec![
                field("op", Value::Enum(unary_operator_name(*op))),
                field("operand", Value::Node(*operand)),
            ],
        ),
        Expr::Lambda { args, body } => (
            "Lambda",
            vec![
                field("args", Value::Node(*args)),
                field("body", Value::Node(*body)),
            ],
        ),
        Expr::IfExp { test, body, orelse } => (
            "IfExp",
            vec![
                field("test", Value::Node(*test)),
                field("body", Value::Node(*body)),
                field("orelse", Value::Node(*orelse)),
            ],
        ),
        Expr::Dict { keys, values } => (
            "Dict",
            vec![
                field("keys", Value::OptionalNodes(*keys)),
                field("values", Value::Nodes(*values)),
            ],
        ),
        Expr::Set { elts } => ("Set", vec![field("elts", Value::Nodes(*elts))]),
        Expr::ListComp { elt, generators } => (
            "ListComp",
            vec![
                field("elt", Value::Node(*elt)),
                field("generators", Value::Nodes(*generators)),
            ],
        ),
        Expr::SetComp { elt, generators } => (
            "SetComp",
            vec![
                field("elt", Value::Node(*elt)),
                field("generators", Value::Nodes(*generators)),
            ],
        ),
        Expr::DictComp {
            key,
            value,
            generators,
        } => (
            "DictComp",
            vec![
                field("key", Value::Node(*key)),
                field("value", Value::Node(*value)),
                field("generators", Value::Nodes(*generators)),
            ],
        ),
        Expr::GeneratorExp { elt, generators } => (
            "GeneratorExp",
            vec![
                field("elt", Value::Node(*elt)),
                field("generators", Value::Nodes(*generators)),
            ],
        ),
        Expr::Await { value } => ("Await", vec![field("value", Value::Node(*value))]),
        Expr::Yield { value } => ("Yield", vec![field("value", Value::OptionalNode(*value))]),
        Expr::YieldFrom { value } => ("YieldFrom", vec![field("value", Value::Node(*value))]),
        Expr::Compare {
            left,
            ops,
            comparators,
        } => (
            "Compare",
            vec![
                field("left", Value::Node(*left)),
                field("ops", Value::Enums(*ops)),
                field("comparators", Value::Nodes(*comparators)),
            ],
        ),
        Expr::Call {
            func,
            args,
            keywords,
        } => (
            "Call",
            vec![
                field("func", Value::Node(*func)),
                field("args", Value::Nodes(*args)),
                field("keywords", Value::Nodes(*keywords)),
            ],
        ),
        Expr::FormattedValue {
            value,
            conversion,
            format_spec,
        } => (
            "FormattedValue",
            vec![
                field("value", Value::Node(*value)),
                field("conversion", Value::Int(*conversion)),
                field("format_spec", Value::OptionalNode(*format_spec)),
            ],
        ),
        Expr::Interpolation {
            value,
            str,
            conversion,
            format_spec,
        } => (
            "Interpolation",
            vec![
                field("value", Value::Node(*value)),
                field("str", Value::Constant(*str)),
                field("conversion", Value::Int(*conversion)),
                field("format_spec", Value::OptionalNode(*format_spec)),
            ],
        ),
        Expr::JoinedStr { values } => ("JoinedStr", vec![field("values", Value::Nodes(*values))]),
        Expr::TemplateStr { values } => {
            ("TemplateStr", vec![field("values", Value::Nodes(*values))])
        }
        Expr::Constant { value, kind } => (
            "Constant",
            vec![
                field("value", Value::Constant(*value)),
                field("kind", Value::OptionalString(*kind)),
            ],
        ),
        Expr::Attribute { value, attr, ctx } => (
            "Attribute",
            vec![
                field("value", Value::Node(*value)),
                field("attr", Value::Identifier(*attr)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::Subscript { value, slice, ctx } => (
            "Subscript",
            vec![
                field("value", Value::Node(*value)),
                field("slice", Value::Node(*slice)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::Starred { value, ctx } => (
            "Starred",
            vec![
                field("value", Value::Node(*value)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::Name { id, ctx } => (
            "Name",
            vec![
                field("id", Value::Identifier(*id)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::List { elts, ctx } => (
            "List",
            vec![
                field("elts", Value::Nodes(*elts)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::Tuple { elts, ctx } => (
            "Tuple",
            vec![
                field("elts", Value::Nodes(*elts)),
                field("ctx", Value::Enum(expr_context_name(*ctx))),
            ],
        ),
        Expr::Slice { lower, upper, step } => (
            "Slice",
            vec![
                field("lower", Value::OptionalNode(*lower)),
                field("upper", Value::OptionalNode(*upper)),
                field("step", Value::OptionalNode(*step)),
            ],
        ),
    }
}

fn except_handler_fields(kind: &ExceptHandler) -> (&'static str, Vec<Field>) {
    match kind {
        ExceptHandler::ExceptHandler { type_, name, body } => (
            "ExceptHandler",
            vec![
                field("type", Value::OptionalNode(*type_)),
                field("name", Value::OptionalIdentifier(*name)),
                field("body", Value::Nodes(*body)),
            ],
        ),
    }
}

fn pattern_fields(kind: &Pattern) -> (&'static str, Vec<Field>) {
    match kind {
        Pattern::MatchValue { value } => ("MatchValue", vec![field("value", Value::Node(*value))]),
        Pattern::MatchSingleton { value } => (
            "MatchSingleton",
            vec![field("value", Value::Constant(*value))],
        ),
        Pattern::MatchSequence { patterns } => (
            "MatchSequence",
            vec![field("patterns", Value::Nodes(*patterns))],
        ),
        Pattern::MatchMapping {
            keys,
            patterns,
            rest,
        } => (
            "MatchMapping",
            vec![
                field("keys", Value::Nodes(*keys)),
                field("patterns", Value::Nodes(*patterns)),
                field("rest", Value::OptionalIdentifier(*rest)),
            ],
        ),
        Pattern::MatchClass {
            cls,
            patterns,
            kwd_attrs,
            kwd_patterns,
        } => (
            "MatchClass",
            vec![
                field("cls", Value::Node(*cls)),
                field("patterns", Value::Nodes(*patterns)),
                field("kwd_attrs", Value::Identifiers(*kwd_attrs)),
                field("kwd_patterns", Value::Nodes(*kwd_patterns)),
            ],
        ),
        Pattern::MatchStar { name } => (
            "MatchStar",
            vec![field("name", Value::OptionalIdentifier(*name))],
        ),
        Pattern::MatchAs { pattern, name } => (
            "MatchAs",
            vec![
                field("pattern", Value::OptionalNode(*pattern)),
                field("name", Value::OptionalIdentifier(*name)),
            ],
        ),
        Pattern::MatchOr { patterns } => {
            ("MatchOr", vec![field("patterns", Value::Nodes(*patterns))])
        }
    }
}

fn type_ignore_fields(kind: &TypeIgnore) -> (&'static str, Vec<Field>) {
    match kind {
        TypeIgnore::TypeIgnore { lineno, tag } => (
            "TypeIgnore",
            vec![
                field("lineno", Value::Int(*lineno)),
                field("tag", Value::String(*tag)),
            ],
        ),
    }
}

fn type_param_fields(kind: &TypeParam) -> (&'static str, Vec<Field>) {
    match kind {
        TypeParam::TypeVar {
            name,
            bound,
            default_value,
        } => (
            "TypeVar",
            vec![
                field("name", Value::Identifier(*name)),
                field("bound", Value::OptionalNode(*bound)),
                field("default_value", Value::OptionalNode(*default_value)),
            ],
        ),
        TypeParam::ParamSpec {
            name,
            default_value,
        } => (
            "ParamSpec",
            vec![
                field("name", Value::Identifier(*name)),
                field("default_value", Value::OptionalNode(*default_value)),
            ],
        ),
        TypeParam::TypeVarTuple {
            name,
            default_value,
        } => (
            "TypeVarTuple",
            vec![
                field("name", Value::Identifier(*name)),
                field("default_value", Value::OptionalNode(*default_value)),
            ],
        ),
    }
}

pub(crate) fn node_fields(kind: &NodeKind) -> (&'static str, Vec<Field>) {
    match kind {
        NodeKind::Mod(group) => mod_fields(group),
        NodeKind::Stmt(group) => stmt_fields(group),
        NodeKind::Expr(group) => expr_fields(group),
        NodeKind::Comprehension(node) => (
            "comprehension",
            vec![
                field("target", Value::Node(node.target)),
                field("iter", Value::Node(node.iter)),
                field("ifs", Value::Nodes(node.ifs)),
                field("is_async", Value::Int(node.is_async)),
            ],
        ),
        NodeKind::ExceptHandler(group) => except_handler_fields(group),
        NodeKind::Arguments(node) => (
            "arguments",
            vec![
                field("posonlyargs", Value::Nodes(node.posonlyargs)),
                field("args", Value::Nodes(node.args)),
                field("vararg", Value::OptionalNode(node.vararg)),
                field("kwonlyargs", Value::Nodes(node.kwonlyargs)),
                field("kw_defaults", Value::OptionalNodes(node.kw_defaults)),
                field("kwarg", Value::OptionalNode(node.kwarg)),
                field("defaults", Value::Nodes(node.defaults)),
            ],
        ),
        NodeKind::Arg(node) => (
            "arg",
            vec![
                field("arg", Value::Identifier(node.arg)),
                field("annotation", Value::OptionalNode(node.annotation)),
                field("type_comment", Value::OptionalString(node.type_comment)),
            ],
        ),
        NodeKind::Keyword(node) => (
            "keyword",
            vec![
                field("arg", Value::OptionalIdentifier(node.arg)),
                field("value", Value::Node(node.value)),
            ],
        ),
        NodeKind::Alias(node) => (
            "alias",
            vec![
                field("name", Value::Identifier(node.name)),
                field("asname", Value::OptionalIdentifier(node.asname)),
            ],
        ),
        NodeKind::WithItem(node) => (
            "withitem",
            vec![
                field("context_expr", Value::Node(node.context_expr)),
                field("optional_vars", Value::OptionalNode(node.optional_vars)),
            ],
        ),
        NodeKind::MatchCase(node) => (
            "match_case",
            vec![
                field("pattern", Value::Node(node.pattern)),
                field("guard", Value::OptionalNode(node.guard)),
                field("body", Value::Nodes(node.body)),
            ],
        ),
        NodeKind::Pattern(group) => pattern_fields(group),
        NodeKind::TypeIgnore(group) => type_ignore_fields(group),
        NodeKind::TypeParam(group) => type_param_fields(group),
    }
}
