use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Operator, UnaryOperator};
use seedbed_python_ast::Ast;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum PythonType {
    String,
    Bytes,
    Bool,
    Integer,
    Float,
    Complex,
    None,
    Ellipsis,
    Dict,
    List,
    Set,
    Tuple,
    Generator,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Resolved {
    Atom(PythonType),
    Union,
    Unknown,
    TypeError,
}

#[derive(Clone, Copy)]
enum Step {
    Visit(NodeId),
    Union(usize),
    Unary(UnaryOperator),
    Binary(Operator),
    Modulo(NodeId),
}

struct Inference<'ast> {
    ast: &'ast Ast,
    waiting: Vec<Step>,
    found: Vec<Resolved>,
}

impl Inference<'_> {
    fn pop(&mut self) -> Resolved {
        self.found.pop().unwrap_or(Resolved::Unknown)
    }

    fn atom(&mut self, found: PythonType) {
        self.found.push(Resolved::Atom(found));
    }

    fn run(&mut self, step: Step) {
        match step {
            Step::Visit(node) => self.visit(node),
            Step::Union(count) => {
                let mut joined = self.pop();
                for _ in 1..count {
                    joined = union(joined, self.pop());
                }
                self.found.push(joined);
            }
            Step::Unary(operator) => {
                let operand = self.pop();
                self.found.push(unary(operator, operand));
            }
            Step::Binary(operator) => {
                let right = self.pop();
                let left = self.pop();
                self.found.push(binary(operator, left, right));
            }
            Step::Modulo(right) => {
                let left = self.pop();
                self.found.push(left);
                let text = [PythonType::String, PythonType::Bytes].map(Resolved::Atom);
                if !text.contains(&left) {
                    self.waiting.push(Step::Binary(Operator::Mod));
                    self.waiting.push(Step::Visit(right));
                }
            }
        }
    }

    fn visit(&mut self, node: NodeId) {
        let ast = self.ast;
        let NodeKind::Expr(expression) = ast.kind(node) else {
            self.found.push(Resolved::Unknown);
            return;
        };
        match expression {
            Expr::NamedExpr { value, .. } => self.waiting.push(Step::Visit(*value)),
            Expr::IfExp { body, orelse, .. } => {
                let branches = [Step::Visit(*orelse), Step::Visit(*body)];
                self.waiting.push(Step::Union(branches.len()));
                self.waiting.extend(branches);
            }
            Expr::BoolOp { values, .. } => {
                let values = ast.list(*values);
                self.waiting.push(Step::Union(values.len()));
                self.waiting
                    .extend(values.iter().map(|value| Step::Visit(*value)));
            }
            Expr::UnaryOp { op, operand } => {
                self.waiting.push(Step::Unary(*op));
                self.waiting.push(Step::Visit(*operand));
            }
            Expr::BinOp {
                left,
                op: Operator::Mod,
                right,
            } => {
                self.waiting.push(Step::Modulo(*right));
                self.waiting.push(Step::Visit(*left));
            }
            Expr::BinOp { left, op, right } => {
                self.waiting.push(Step::Binary(*op));
                self.waiting.push(Step::Visit(*right));
                self.waiting.push(Step::Visit(*left));
            }
            Expr::Constant { value, .. } => self.atom(constant(value.kind)),
            Expr::Dict { .. } | Expr::DictComp { .. } => self.atom(PythonType::Dict),
            Expr::Set { .. } | Expr::SetComp { .. } => self.atom(PythonType::Set),
            Expr::List { .. } | Expr::ListComp { .. } => self.atom(PythonType::List),
            Expr::Tuple { .. } => self.atom(PythonType::Tuple),
            Expr::GeneratorExp { .. } => self.atom(PythonType::Generator),
            Expr::JoinedStr { .. } => self.atom(PythonType::String),
            Expr::TemplateStr { .. }
            | Expr::Lambda { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. }
            | Expr::Starred { .. }
            | Expr::Name { .. }
            | Expr::Slice { .. } => self.found.push(Resolved::Unknown),
        }
    }
}

pub(super) fn of(ast: &Ast, node: NodeId) -> Resolved {
    let mut inference = Inference {
        ast,
        waiting: vec![Step::Visit(node)],
        found: Vec::new(),
    };
    while let Some(step) = inference.waiting.pop() {
        inference.run(step);
    }
    inference.pop()
}

pub(super) fn may_be(ast: &Ast, node: NodeId, wanted: &[PythonType]) -> bool {
    match of(ast, node) {
        Resolved::Unknown => true,
        Resolved::Atom(found) => wanted.contains(&found),
        Resolved::Union | Resolved::TypeError => false,
    }
}

fn constant(kind: LiteralKind) -> PythonType {
    match kind {
        LiteralKind::Str => PythonType::String,
        LiteralKind::Bytes => PythonType::Bytes,
        LiteralKind::Int => PythonType::Integer,
        LiteralKind::Float => PythonType::Float,
        LiteralKind::Complex => PythonType::Complex,
        LiteralKind::True | LiteralKind::False => PythonType::Bool,
        LiteralKind::None => PythonType::None,
        LiteralKind::Ellipsis => PythonType::Ellipsis,
    }
}

fn rank(found: PythonType) -> Option<u8> {
    match found {
        PythonType::Bool => Some(0),
        PythonType::Integer => Some(1),
        PythonType::Float => Some(2),
        PythonType::Complex => Some(3),
        PythonType::String
        | PythonType::Bytes
        | PythonType::None
        | PythonType::Ellipsis
        | PythonType::Dict
        | PythonType::List
        | PythonType::Set
        | PythonType::Tuple
        | PythonType::Generator => None,
    }
}

fn coerce(left: PythonType, right: PythonType) -> Option<PythonType> {
    let wider = rank(left)?.max(rank(right)?);
    Some(match wider {
        3 => PythonType::Complex,
        2 => PythonType::Float,
        _ => PythonType::Integer,
    })
}

fn union(left: Resolved, right: Resolved) -> Resolved {
    match (left, right) {
        (Resolved::TypeError, _) | (_, Resolved::TypeError) => Resolved::TypeError,
        (Resolved::Unknown, _) | (_, Resolved::Unknown) => Resolved::Unknown,
        (Resolved::Union, _) | (_, Resolved::Union) => Resolved::Union,
        (Resolved::Atom(left), Resolved::Atom(right)) if left == right => Resolved::Atom(left),
        (Resolved::Atom(left), Resolved::Atom(right)) => match (rank(left), rank(right)) {
            (Some(lower), Some(higher)) if lower < higher => Resolved::Atom(right),
            (Some(_), Some(_)) => Resolved::Atom(left),
            (_, _) => Resolved::Union,
        },
    }
}

fn unary(operator: UnaryOperator, operand: Resolved) -> Resolved {
    let number = |found| match found {
        PythonType::Bool => Some(PythonType::Integer),
        PythonType::Integer | PythonType::Float | PythonType::Complex => Some(found),
        PythonType::String
        | PythonType::Bytes
        | PythonType::None
        | PythonType::Ellipsis
        | PythonType::Dict
        | PythonType::List
        | PythonType::Set
        | PythonType::Tuple
        | PythonType::Generator => None,
    };
    let result = match (operator, operand) {
        (UnaryOperator::Not, _) => Some(PythonType::Bool),
        (UnaryOperator::Invert, Resolved::Atom(found)) => {
            number(found).filter(|found| *found == PythonType::Integer)
        }
        (UnaryOperator::UAdd | UnaryOperator::USub, Resolved::Atom(found)) => number(found),
        (_, Resolved::Union | Resolved::Unknown | Resolved::TypeError) => return Resolved::Unknown,
    };
    result.map_or(Resolved::TypeError, Resolved::Atom)
}

fn binary(operator: Operator, left: Resolved, right: Resolved) -> Resolved {
    let (Resolved::Atom(left), Resolved::Atom(right)) = (left, right) else {
        return Resolved::Unknown;
    };
    let same = |kinds: &[PythonType]| (left == right && kinds.contains(&left)).then_some(left);
    let repeated = |text, count| text == PythonType::String && count == PythonType::Integer;
    let result = match operator {
        Operator::Add => same(&[
            PythonType::String,
            PythonType::Bytes,
            PythonType::List,
            PythonType::Tuple,
        ])
        .or_else(|| coerce(left, right)),
        Operator::Sub => same(&[PythonType::Set]).or_else(|| coerce(left, right)),
        Operator::Mult if repeated(left, right) || repeated(right, left) => {
            Some(PythonType::String)
        }
        Operator::Mult | Operator::FloorDiv | Operator::Pow => coerce(left, right),
        Operator::Div => coerce(left, right).map(|found| {
            if found == PythonType::Integer {
                PythonType::Float
            } else {
                found
            }
        }),
        Operator::BitAnd
        | Operator::BitOr
        | Operator::BitXor
        | Operator::LShift
        | Operator::RShift => coerce(left, right).filter(|found| *found == PythonType::Integer),
        Operator::Mod => {
            return coerce(left, right).map_or(Resolved::Unknown, Resolved::Atom);
        }
        Operator::MatMult => return Resolved::Unknown,
    };
    result.map_or(Resolved::TypeError, Resolved::Atom)
}

#[cfg(test)]
mod tests {
    use seedbed_python::{NodeKind, Stmt};
    use seedbed_python_ast::{Ast, NodeType};

    use super::{PythonType, Resolved, of};

    fn resolved(expression: &str) -> Resolved {
        let Ok(ast) = Ast::read(format!("{expression}\n").into_bytes()) else {
            return Resolved::TypeError;
        };
        let node = ast.of_kind(NodeType::Expr).find_map(|node| {
            if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(node) {
                Some(*value)
            } else {
                None
            }
        });
        node.map_or(Resolved::TypeError, |node| of(&ast, node))
    }

    #[test]
    fn expressions_resolve_to_their_types() {
        let atom = Resolved::Atom;
        for (expression, expected) in [
            ("1", atom(PythonType::Integer)),
            ("1 and True", atom(PythonType::Integer)),
            ("x if y else 1", Resolved::Unknown),
            ("1 if y else ''", Resolved::Union),
            ("-True", atom(PythonType::Integer)),
            ("~1.0", Resolved::TypeError),
            ("not x", atom(PythonType::Bool)),
            ("'a' % x", atom(PythonType::String)),
            ("x % 'a'", Resolved::Unknown),
            ("1 / True", atom(PythonType::Float)),
            ("4 * 'a'", atom(PythonType::String)),
            ("1 + ''", Resolved::TypeError),
            ("x + 1", Resolved::Unknown),
            ("(y := (1,))", atom(PythonType::Tuple)),
            ("f'a'", atom(PythonType::String)),
        ] {
            assert_eq!(resolved(expression), expected, "{expression}");
        }
    }
}
