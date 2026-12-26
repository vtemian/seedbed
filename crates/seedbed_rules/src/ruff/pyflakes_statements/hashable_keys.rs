use std::mem::{Discriminant, discriminant};

use seedbed_python::{BoolOperator, CmpOperator, Expr, NodeId, NodeKind, Operator, UnaryOperator};
use seedbed_python_ast::{Ast, Constant, Field, Integer, NodeType};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    Literal,
    Variable,
}

pub(super) fn shape(ast: &Ast, key: NodeId) -> Option<Shape> {
    if matches!(ast.kind(key), NodeKind::Expr(Expr::Name { .. })) {
        return Some(Shape::Variable);
    }
    let is_literal = matches!(
        ast.kind(key),
        NodeKind::Expr(Expr::Constant { .. } | Expr::Tuple { .. } | Expr::JoinedStr { .. })
    ) || is_signed_literal(ast, key)
        || is_complex_sum(ast, key);
    is_literal.then_some(Shape::Literal)
}

fn is_signed_literal(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::UnaryOp {
            op: UnaryOperator::UAdd | UnaryOperator::USub,
            ..
        })
    ) && is_signed_number(ast, node)
}

fn is_complex_sum(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Add | Operator::Sub,
        right,
    }) = ast.kind(node)
    else {
        return false;
    };
    is_real_part(ast, *left) && matches!(ast.constant(*right), Some(Constant::Imaginary(_)))
}

fn without_signs(ast: &Ast, mut node: NodeId) -> NodeId {
    while let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::UAdd | UnaryOperator::USub,
        operand,
    }) = ast.kind(node)
    {
        node = *operand;
    }
    node
}

fn is_signed_number(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.constant(without_signs(ast, node)),
        Some(Constant::Integer(_) | Constant::Float(_) | Constant::Imaginary(_))
    )
}

fn is_real_part(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.constant(without_signs(ast, node)),
        Some(Constant::Integer(_) | Constant::Float(_))
    )
}

#[derive(PartialEq, Eq, Hash)]
pub(super) enum Part {
    Number(Real, Real),
    Tuple(u32),
    Open(Discriminant<NodeType>, Option<Discriminant<Field>>),
    Close,
    Name(String),
    Text(String),
    Bytes(Vec<u8>),
    Integer(Integer),
    LongInteger(String),
    Float(u64),
    Imaginary(u64),
    Bool(bool),
    Singleton(bool),
    Binary(Discriminant<Operator>),
    Unary(Discriminant<UnaryOperator>),
    Logic(Discriminant<BoolOperator>),
    Comparison(Discriminant<CmpOperator>),
    Flag(u32),
    Debug(String, String),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Real {
    Whole(i128),
    Fraction(u64),
}

impl Real {
    fn from_float(value: f64) -> Self {
        let exact = format!("{value:.0}");
        let same = exact
            .parse::<f64>()
            .is_ok_and(|read| read.to_bits() == value.to_bits());
        match exact.parse::<i128>() {
            Ok(whole) if same && whole.unsigned_abs() <= u128::from(u64::MAX) => Self::Whole(whole),
            _ => Self::Fraction(value.to_bits()),
        }
    }

    fn into_float(self) -> Self {
        match self {
            Self::Whole(whole) => whole.to_string().parse().map_or(self, Self::from_float),
            Self::Fraction(_) => self,
        }
    }

    fn negated(self) -> Self {
        match self {
            Self::Whole(whole) => Self::Whole(-whole),
            Self::Fraction(bits) => Self::Fraction(bits ^ (1 << 63)),
        }
    }
}

enum Pending {
    Negate,
    Join { imaginary: Real },
}

fn number(ast: &Ast, mut node: NodeId) -> Option<(Real, Real)> {
    let mut pending = Vec::new();
    loop {
        if let NodeKind::Expr(Expr::UnaryOp {
            op: op @ (UnaryOperator::UAdd | UnaryOperator::USub),
            operand,
        }) = ast.kind(node)
        {
            if matches!(op, UnaryOperator::USub) {
                pending.push(Pending::Negate);
            }
            node = *operand;
        } else if let NodeKind::Expr(Expr::BinOp {
            left,
            op: op @ (Operator::Add | Operator::Sub),
            right,
        }) = ast.kind(node)
        {
            let Some(Constant::Imaginary(value)) = ast.constant(*right) else {
                return None;
            };
            let mut imaginary = Real::from_float(value);
            if matches!(op, Operator::Sub) {
                imaginary = imaginary.negated();
            }
            pending.push(Pending::Join { imaginary });
            node = *left;
        } else {
            break;
        }
    }
    let zero = Real::Whole(0);
    let mut found = match ast.constant(node)? {
        Constant::Bool(value) => (Real::Whole(i128::from(value)), zero),
        Constant::Integer(value) => (Real::Whole(i128::from(value.small()?)), zero),
        Constant::Float(value) => (Real::from_float(value), zero),
        Constant::Imaginary(value) => (zero, Real::from_float(value)),
        Constant::Text(_) | Constant::Bytes(_) | Constant::None | Constant::Ellipsis => {
            return None;
        }
    };
    while let Some(step) = pending.pop() {
        found = match step {
            Pending::Negate => (found.0.negated(), found.1.negated()),
            Pending::Join { imaginary } if found.1 == zero => (found.0.into_float(), imaginary),
            Pending::Join { .. } => return None,
        };
    }
    Some(found)
}

pub(super) fn read(ast: &Ast, key: NodeId) -> Vec<Part> {
    if let Some((real, imaginary)) = number(ast, key) {
        return vec![Part::Number(real, imaginary)];
    }
    if is_constant_tuple(ast, key) {
        return constant_tuple(ast, key);
    }
    structure(ast, key)
}

fn is_constant_tuple(ast: &Ast, node: NodeId) -> bool {
    if !matches!(ast.kind(node), NodeKind::Expr(Expr::Tuple { .. })) {
        return false;
    }
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            waiting.extend_from_slice(ast.list(*elts));
        } else if !matches!(ast.kind(node), NodeKind::Expr(Expr::Constant { .. }))
            && number(ast, node).is_none()
        {
            return false;
        }
    }
    true
}

fn constant_tuple(ast: &Ast, node: NodeId) -> Vec<Part> {
    let mut found = Vec::new();
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            found.push(Part::Tuple(elts.len));
            waiting.extend(ast.list(*elts).iter().rev());
        } else if let Some((real, imaginary)) = number(ast, node) {
            found.push(Part::Number(real, imaginary));
        } else {
            found.extend(structure(ast, node));
        }
    }
    found
}

enum Step {
    Enter(NodeId),
    Leave,
}

fn structure(ast: &Ast, root: NodeId) -> Vec<Part> {
    let mut found = Vec::new();
    let mut waiting = vec![Step::Enter(root)];
    while let Some(step) = waiting.pop() {
        let Step::Enter(node) = step else {
            found.push(Part::Close);
            continue;
        };
        let field = ast.field(node).filter(|_| !found.is_empty());
        let field = field.map(|field| discriminant(&field));
        let kind = ast.kind(node);
        found.push(Part::Open(discriminant(&NodeType::of(kind)), field));
        scalars(ast, node, &mut found);
        waiting.push(Step::Leave);
        let first = waiting.len();
        waiting.extend(ast.children(node).map(Step::Enter));
        if let Some(children) = waiting.get_mut(first..) {
            children.reverse();
        }
    }
    found
}

fn scalars(ast: &Ast, node: NodeId, found: &mut Vec<Part>) {
    if let Some(constant) = ast.constant(node) {
        let is_long = matches!(&constant, Constant::Integer(value) if value.small().is_none());
        found.push(if is_long {
            Part::LongInteger(ast.text(ast.range(node)).to_owned())
        } else {
            constant_part(constant)
        });
        return;
    }
    match ast.kind(node) {
        NodeKind::Expr(expression) => operands(ast, expression, found),
        NodeKind::Arg(arg) => found.push(name(ast, arg.arg)),
        NodeKind::Keyword(keyword) => found.extend(keyword.arg.map(|arg| name(ast, arg))),
        NodeKind::Comprehension(clause) => found.push(Part::Flag(clause.is_async)),
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => {}
    }
}

fn operands(ast: &Ast, expression: &Expr, found: &mut Vec<Part>) {
    match expression {
        Expr::Name { id, .. } => found.push(name(ast, *id)),
        Expr::Attribute { attr, .. } => found.push(name(ast, *attr)),
        Expr::BinOp { op, .. } => found.push(Part::Binary(discriminant(op))),
        Expr::UnaryOp { op, .. } => found.push(Part::Unary(discriminant(op))),
        Expr::BoolOp { op, .. } => found.push(Part::Logic(discriminant(op))),
        Expr::Compare { ops, .. } => {
            let ops = ast.operators(*ops).iter();
            found.extend(ops.map(|op| Part::Comparison(discriminant(op))));
        }
        Expr::FormattedValue {
            value, conversion, ..
        }
        | Expr::Interpolation {
            value, conversion, ..
        } => {
            found.push(Part::Flag(*conversion));
            found.extend(debug_text(ast, *value));
        }
        Expr::NamedExpr { .. }
        | Expr::Lambda { .. }
        | Expr::IfExp { .. }
        | Expr::Dict { .. }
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
        | Expr::Constant { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::Slice { .. } => {}
    }
}

fn debug_text(ast: &Ast, value: NodeId) -> Option<Part> {
    let range = ast.range(value);
    let after = ast.source().get(range.end..)?;
    let spaced = after.trim_start_matches(|next: char| next.is_whitespace() || next == ')');
    let rest = spaced.strip_prefix('=')?;
    let tail = rest.trim_start();
    let trailing = after.get(..after.len() - tail.len())?;
    let before = ast.source().get(..range.start)?;
    let opened = before.rfind('{')?;
    let leading = before.get(opened + 1..)?;
    Some(Part::Debug(leading.to_owned(), trailing.to_owned()))
}

fn name(ast: &Ast, range: seedbed_python::TextRange) -> Part {
    Part::Name(ast.identifier(range).into_owned())
}

fn constant_part(constant: Constant<'_>) -> Part {
    match constant {
        Constant::Text(text) => Part::Text(text.into_owned()),
        Constant::Bytes(bytes) => Part::Bytes(bytes),
        Constant::Integer(value) => Part::Integer(value),
        Constant::Float(value) => Part::Float(value.to_bits()),
        Constant::Imaginary(value) => Part::Imaginary(value.to_bits()),
        Constant::Bool(value) => Part::Bool(value),
        Constant::None => Part::Singleton(false),
        Constant::Ellipsis => Part::Singleton(true),
    }
}
