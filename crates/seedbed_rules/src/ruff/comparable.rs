use std::borrow::Cow;

use seedbed_python::{
    ExceptHandler, Expr, LiteralKind, NodeId, NodeKind, Pattern, Stmt, TextRange, TypeParam,
};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::ruff::if_chain;

pub(super) fn same(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    all_same(ast, vec![(left, right)])
}

pub(super) fn same_lists(ast: &Ast, left: &[NodeId], right: &[NodeId]) -> bool {
    let waiting = left.iter().copied().zip(right.iter().copied()).rev();
    left.len() == right.len() && all_same(ast, waiting.collect())
}

fn all_same(ast: &Ast, mut waiting: Vec<(NodeId, NodeId)>) -> bool {
    while let Some((left, right)) = waiting.pop() {
        if NodeType::of(ast.kind(left)) != NodeType::of(ast.kind(right))
            || own(ast, left) != own(ast, right)
        {
            return false;
        }
        let first = waiting.len();
        let mut rights = ast.children(right);
        for child in ast.children(left) {
            let Some(other) = rights.next() else {
                return false;
            };
            if ast.field(child) != ast.field(other) {
                return false;
            }
            waiting.push((child, other));
        }
        if rights.next().is_some() {
            return false;
        }
        waiting[first..].reverse();
    }
    true
}

#[derive(Default, PartialEq)]
struct Own<'ast> {
    code: usize,
    name: Option<Cow<'ast, str>>,
    other: Option<Cow<'ast, str>>,
    names: Vec<Cow<'ast, str>>,
    present: Vec<bool>,
    constant: Option<Constant<'ast>>,
}

fn own(ast: &Ast, node: NodeId) -> Own<'_> {
    let mut own = Own::default();
    match ast.kind(node) {
        NodeKind::Stmt(statement) => own_statement(ast, node, statement, &mut own),
        NodeKind::Expr(expression) => own_expression(ast, node, expression, &mut own),
        NodeKind::Comprehension(comprehension) => {
            own.code = usize::from(comprehension.is_async != 0);
        }
        NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, .. }) => {
            own.name = identifier(ast, *name);
        }
        NodeKind::Arguments(arguments) => {
            let defaults = ast.optional_list(arguments.kw_defaults);
            own.present = defaults.iter().map(Option::is_some).collect();
        }
        NodeKind::Arg(argument) => own.name = identifier(ast, Some(argument.arg)),
        NodeKind::Keyword(keyword) => own.name = identifier(ast, keyword.arg),
        NodeKind::Alias(alias) => {
            own.name = identifier(ast, Some(alias.name));
            own.other = identifier(ast, alias.asname);
        }
        NodeKind::Pattern(pattern) => own_pattern(ast, pattern, &mut own),
        NodeKind::TypeParam(
            TypeParam::TypeVar { name, .. }
            | TypeParam::ParamSpec { name, .. }
            | TypeParam::TypeVarTuple { name, .. },
        ) => own.name = identifier(ast, Some(*name)),
        NodeKind::Mod(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::TypeIgnore(_) => {}
    }
    own
}

fn identifier(ast: &Ast, range: Option<TextRange>) -> Option<Cow<'_, str>> {
    range.map(|range| ast.identifier(range))
}

fn own_statement<'ast>(ast: &'ast Ast, node: NodeId, statement: &Stmt, own: &mut Own<'ast>) {
    match statement {
        Stmt::FunctionDef { name, .. }
        | Stmt::AsyncFunctionDef { name, .. }
        | Stmt::ClassDef { name, .. } => own.name = identifier(ast, Some(*name)),
        Stmt::AugAssign { op, .. } => own.code = operator_code(*op),
        Stmt::AnnAssign { simple, .. } => own.code = usize::from(*simple != 0),
        Stmt::ImportFrom { module, level, .. } => {
            own.name = identifier(ast, *module);
            own.code = level
                .and_then(|level| usize::try_from(level).ok())
                .unwrap_or(0);
        }
        Stmt::Global { names } | Stmt::Nonlocal { names } => {
            let start = usize::try_from(names.start).unwrap_or_default();
            let length = usize::try_from(names.len).unwrap_or_default();
            let ranges = ast.tree().identifiers.iter().skip(start).take(length);
            own.names = ranges.map(|range| ast.identifier(*range)).collect();
        }
        Stmt::If { .. } => own.code = usize::from(if_chain::is_elif(ast, node)),
        Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Assign { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::For { .. }
        | Stmt::AsyncFor { .. }
        | Stmt::While { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Match { .. }
        | Stmt::Raise { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => {}
    }
}

fn own_expression<'ast>(ast: &'ast Ast, node: NodeId, expression: &Expr, own: &mut Own<'ast>) {
    match expression {
        Expr::BoolOp { op, .. } => {
            own.code = usize::from(matches!(op, seedbed_python::BoolOperator::Or));
        }
        Expr::BinOp { op, .. } => own.code = operator_code(*op),
        Expr::UnaryOp { op, .. } => own.code = unary_code(*op),
        Expr::Compare { ops, .. } => {
            let codes = ast.operators(*ops).iter();
            own.code = codes.fold(1, |code, op| code.wrapping_mul(11) + compare_code(*op));
        }
        Expr::Dict { keys, .. } => {
            own.present = ast
                .optional_list(*keys)
                .iter()
                .map(Option::is_some)
                .collect();
        }
        Expr::FormattedValue { conversion, .. } | Expr::Interpolation { conversion, .. } => {
            own.code = usize::try_from(*conversion).unwrap_or_default();
        }
        Expr::Constant { .. } => own.constant = ast.constant(node),
        Expr::Attribute { attr, .. } => own.name = identifier(ast, Some(*attr)),
        Expr::Name { id, .. } => own.name = identifier(ast, Some(*id)),
        Expr::NamedExpr { .. }
        | Expr::Lambda { .. }
        | Expr::IfExp { .. }
        | Expr::Set { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::DictComp { .. }
        | Expr::GeneratorExp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Call { .. }
        | Expr::JoinedStr { .. }
        | Expr::TemplateStr { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::Slice { .. } => {}
    }
}

fn own_pattern<'ast>(ast: &'ast Ast, pattern: &Pattern, own: &mut Own<'ast>) {
    match pattern {
        Pattern::MatchSingleton { value } => own.code = literal_code(value.kind),
        Pattern::MatchMapping { rest, .. } => own.name = identifier(ast, *rest),
        Pattern::MatchClass { kwd_attrs, .. } => {
            let start = usize::try_from(kwd_attrs.start).unwrap_or_default();
            let length = usize::try_from(kwd_attrs.len).unwrap_or_default();
            let ranges = ast.tree().identifiers.iter().skip(start).take(length);
            own.names = ranges.map(|range| ast.identifier(*range)).collect();
        }
        Pattern::MatchStar { name } | Pattern::MatchAs { name, .. } => {
            own.name = identifier(ast, *name);
        }
        Pattern::MatchValue { .. } | Pattern::MatchSequence { .. } | Pattern::MatchOr { .. } => {}
    }
}

fn literal_code(kind: LiteralKind) -> usize {
    match kind {
        LiteralKind::Int => 0,
        LiteralKind::Float => 1,
        LiteralKind::Complex => 2,
        LiteralKind::Str => 3,
        LiteralKind::Bytes => 4,
        LiteralKind::True => 5,
        LiteralKind::False => 6,
        LiteralKind::None => 7,
        LiteralKind::Ellipsis => 8,
    }
}

fn operator_code(op: seedbed_python::Operator) -> usize {
    use seedbed_python::Operator;
    match op {
        Operator::Add => 0,
        Operator::Sub => 1,
        Operator::Mult => 2,
        Operator::MatMult => 3,
        Operator::Div => 4,
        Operator::Mod => 5,
        Operator::Pow => 6,
        Operator::LShift => 7,
        Operator::RShift => 8,
        Operator::BitOr => 9,
        Operator::BitXor => 10,
        Operator::BitAnd => 11,
        Operator::FloorDiv => 12,
    }
}

fn unary_code(op: seedbed_python::UnaryOperator) -> usize {
    use seedbed_python::UnaryOperator;
    match op {
        UnaryOperator::Invert => 0,
        UnaryOperator::Not => 1,
        UnaryOperator::UAdd => 2,
        UnaryOperator::USub => 3,
    }
}

fn compare_code(op: seedbed_python::CmpOperator) -> usize {
    use seedbed_python::CmpOperator;
    match op {
        CmpOperator::Eq => 0,
        CmpOperator::NotEq => 1,
        CmpOperator::Lt => 2,
        CmpOperator::LtE => 3,
        CmpOperator::Gt => 4,
        CmpOperator::GtE => 5,
        CmpOperator::Is => 6,
        CmpOperator::IsNot => 7,
        CmpOperator::In => 8,
        CmpOperator::NotIn => 9,
    }
}
