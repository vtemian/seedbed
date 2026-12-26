use seedbed_python::{
    Arg, Arguments, BoolOperator, CmpOperator, CmpOperatorList, Comprehension, Expr, Keyword,
    NodeId, NodeKind, NodeList, Operator, OptionalNodeList, TextRange, TokenKind, UnaryOperator,
};
use seedbed_python_ast::{Ast, Constant};

use crate::ruff::line_width;

pub(super) const ASSIGN: u8 = 3;
pub(super) const COMPREHENSION_TARGET: u8 = 19;
pub(super) const COMPREHENSION_ELEMENT: u8 = 27;
pub(super) const IF_EXP: u8 = 27;
pub(super) const COMPREHENSION: u8 = 29;
pub(super) const NOT: u8 = 35;

const NAMED_EXPR: u8 = 1;
const YIELD: u8 = 7;
const SLICE: u8 = 13;
const SUBSCRIPT: u8 = 13;
const TUPLE: u8 = 19;
pub(super) const COMMA: u8 = 21;
const LAMBDA: u8 = 27;
const AWAIT: u8 = 57;
const MAX: u8 = 63;

struct Measure<'ast> {
    ast: &'ast Ast,
    width: usize,
    waiting: Vec<(NodeId, u8)>,
}

pub(super) fn of(ast: &Ast, node: NodeId, level: u8) -> usize {
    let mut measure = Measure {
        ast,
        width: 0,
        waiting: vec![(node, level)],
    };
    while let Some((node, level)) = measure.waiting.pop() {
        measure.node(node, level);
    }
    measure.width
}

pub(super) fn compare_operator(op: CmpOperator) -> usize {
    match op {
        CmpOperator::Lt | CmpOperator::Gt => 3,
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::LtE
        | CmpOperator::GtE
        | CmpOperator::Is
        | CmpOperator::In => 4,
        CmpOperator::IsNot | CmpOperator::NotIn => 8,
    }
}

impl Measure<'_> {
    fn add(&mut self, width: usize) {
        self.width += width;
    }

    fn visit(&mut self, node: NodeId, level: u8) {
        self.waiting.push((node, level));
    }

    fn group(&mut self, level: u8, own: u8) {
        if level > own {
            self.add(2);
        }
    }

    fn joined(&mut self, list: NodeList, level: u8, separator: usize) {
        let nodes = self.ast.list(list);
        self.add(separator * nodes.len().saturating_sub(1));
        self.waiting.extend(nodes.iter().map(|node| (*node, level)));
    }

    fn bracketed(&mut self, list: NodeList) {
        self.add(2);
        self.joined(list, COMMA, 2);
    }

    fn comprehension(&mut self, elt: NodeId, generators: NodeList) {
        self.add(2);
        self.visit(elt, COMPREHENSION_ELEMENT);
        self.generators(generators);
    }

    fn generators(&mut self, generators: NodeList) {
        for generator in self.ast.list(generators) {
            let NodeKind::Comprehension(Comprehension {
                target,
                iter,
                ifs,
                is_async,
            }) = self.ast.kind(*generator)
            else {
                continue;
            };
            self.add(if *is_async == 0 { 9 } else { 15 });
            self.visit(*target, COMPREHENSION_TARGET);
            self.visit(*iter, COMPREHENSION);
            for condition in self.ast.list(*ifs) {
                self.add(4);
                self.visit(*condition, COMPREHENSION);
            }
        }
    }

    fn node(&mut self, node: NodeId, level: u8) {
        let ast = self.ast;
        let NodeKind::Expr(expression) = ast.kind(node) else {
            return;
        };
        match expression {
            Expr::BoolOp { op, values } => self.boolean(*op, *values, level),
            Expr::NamedExpr { target, value } => {
                self.group(level, NAMED_EXPR);
                self.add(4);
                self.visit(*target, NAMED_EXPR);
                self.visit(*value, NAMED_EXPR + 1);
            }
            Expr::BinOp { left, op, right } => self.arithmetic(*left, *op, *right, level),
            Expr::UnaryOp { op, operand } => {
                let (width, own) = match op {
                    UnaryOperator::Not => (4, NOT),
                    UnaryOperator::Invert | UnaryOperator::UAdd | UnaryOperator::USub => (1, 53),
                };
                self.group(level, own);
                self.add(width);
                self.visit(*operand, own);
            }
            Expr::Lambda { args, body } => self.lambda(*args, *body, level),
            Expr::IfExp { test, body, orelse } => {
                self.group(level, IF_EXP);
                self.add(10);
                self.visit(*body, IF_EXP + 1);
                self.visit(*test, IF_EXP + 1);
                self.visit(*orelse, IF_EXP);
            }
            Expr::Dict { .. }
            | Expr::Set { .. }
            | Expr::List { .. }
            | Expr::Tuple { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. } => self.collection(expression, level),
            Expr::Await { value } => {
                self.group(level, AWAIT);
                self.add(6);
                self.visit(*value, MAX);
            }
            Expr::Yield { value } => {
                self.group(level, YIELD);
                self.add(5);
                if let Some(value) = value {
                    self.add(1);
                    self.visit(*value, YIELD + 1);
                }
            }
            Expr::YieldFrom { value } => {
                self.group(level, YIELD);
                self.add(11);
                self.visit(*value, MAX);
            }
            Expr::Compare {
                left,
                ops,
                comparators,
            } => {
                self.group(level, 37);
                self.visit(*left, 38);
                self.comparisons(*ops, *comparators);
            }
            Expr::Call {
                func,
                args,
                keywords,
            } => self.call(*func, *args, *keywords),
            Expr::Constant { .. } => self.add(constant(ast, node)),
            Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. } => self.add(parts(ast, node)),
            Expr::Attribute { value, attr, .. } => self.attribute(*value, *attr),
            Expr::Subscript { value, slice, .. } => {
                self.add(2);
                self.visit(*value, MAX);
                self.visit(*slice, SUBSCRIPT);
            }
            Expr::Starred { value, .. } => {
                self.add(1);
                self.visit(*value, MAX);
            }
            Expr::Name { id, .. } => self.add(line_width::of(&ast.identifier(*id))),
            Expr::Slice { lower, upper, step } => {
                self.add(1 + usize::from(step.is_some()));
                let parts = [lower, upper, step].into_iter().flatten();
                self.waiting.extend(parts.map(|part| (*part, SLICE)));
            }
        }
    }

    fn boolean(&mut self, op: BoolOperator, values: NodeList, level: u8) {
        let (width, own) = match op {
            BoolOperator::And => (5, 33),
            BoolOperator::Or => (4, 31),
        };
        self.group(level, own);
        self.joined(values, own + 1, width);
    }

    fn arithmetic(&mut self, left: NodeId, op: Operator, right: NodeId, level: u8) {
        let (width, own) = binary(op);
        let rassoc = u8::from(matches!(op, Operator::Pow));
        self.group(level, own);
        self.add(width + 2);
        self.visit(left, own + rassoc);
        self.visit(right, own + 1 - rassoc);
    }

    fn comparisons(&mut self, ops: CmpOperatorList, comparators: NodeList) {
        for op in self.ast.operators(ops) {
            self.add(compare_operator(*op));
        }
        for comparator in self.ast.list(comparators) {
            self.visit(*comparator, 38);
        }
    }

    fn attribute(&mut self, value: NodeId, attr: TextRange) {
        let is_integer = matches!(self.ast.constant(value), Some(Constant::Integer(_)));
        let name = line_width::of(&self.ast.identifier(attr));
        self.add(1 + usize::from(is_integer) * 2 + name);
        self.visit(value, MAX);
    }

    fn collection(&mut self, expression: &Expr, level: u8) {
        match expression {
            Expr::Set { elts } | Expr::List { elts, .. } => self.bracketed(*elts),
            Expr::Tuple { elts, .. } => match self.ast.list(*elts).len() {
                0 => self.add(2),
                length => {
                    self.group(level, TUPLE);
                    self.add(usize::from(length == 1));
                    self.joined(*elts, COMMA, 2);
                }
            },
            Expr::Dict { keys, values } => self.dict(*keys, *values),
            Expr::ListComp { elt, generators }
            | Expr::SetComp { elt, generators }
            | Expr::GeneratorExp { elt, generators } => self.comprehension(*elt, *generators),
            Expr::DictComp {
                key,
                value,
                generators,
            } => {
                self.add(2);
                self.visit(*key, COMPREHENSION_ELEMENT);
                self.comprehension(*value, *generators);
            }
            Expr::BoolOp { .. }
            | Expr::NamedExpr { .. }
            | Expr::BinOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::Constant { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. }
            | Expr::Starred { .. }
            | Expr::Name { .. }
            | Expr::Slice { .. } => {}
        }
    }

    fn call(&mut self, func: NodeId, args: NodeList, keywords: NodeList) {
        let ast = self.ast;
        self.visit(func, MAX);
        self.add(2);
        let (args, keywords) = (ast.list(args), ast.list(keywords));
        if let ([only], []) = (args, keywords)
            && let NodeKind::Expr(Expr::GeneratorExp { elt, generators }) = ast.kind(*only)
        {
            self.visit(*elt, COMMA);
            self.generators(*generators);
            return;
        }
        self.add(2 * (args.len() + keywords.len()).saturating_sub(1));
        self.waiting.extend(args.iter().map(|arg| (*arg, COMMA)));
        for keyword in keywords {
            self.keyword(*keyword);
        }
    }

    fn keyword(&mut self, keyword: NodeId) {
        let NodeKind::Keyword(Keyword { arg, value }) = self.ast.kind(keyword) else {
            return;
        };
        if let Some(arg) = arg {
            self.add(1 + line_width::of(&self.ast.identifier(*arg)));
            self.visit(*value, COMMA);
        } else {
            self.add(2);
            self.visit(*value, MAX);
        }
    }

    fn dict(&mut self, keys: OptionalNodeList, values: NodeList) {
        let ast = self.ast;
        let keys = ast.optional_list(keys);
        self.add(2 + 2 * keys.len() + 2 * keys.len().saturating_sub(1));
        for (key, value) in keys.iter().zip(ast.list(values)) {
            match key {
                Some(key) => {
                    self.visit(*key, COMMA);
                    self.visit(*value, COMMA);
                }
                None => self.visit(*value, MAX),
            }
        }
    }

    fn lambda(&mut self, args: NodeId, body: NodeId, level: u8) {
        self.group(level, LAMBDA);
        self.add(8);
        self.visit(body, LAMBDA);
        let NodeKind::Arguments(arguments) = self.ast.kind(args) else {
            return;
        };
        self.parameters(arguments);
    }

    fn parameters(&mut self, arguments: &Arguments) {
        let ast = self.ast;
        let only = ast.list(arguments.posonlyargs);
        let positional = only.iter().chain(ast.list(arguments.args));
        let named = ast.list(arguments.kwonlyargs);
        let defaults = ast.list(arguments.defaults);
        let keyword_defaults = ast.optional_list(arguments.kw_defaults);
        let mut count = 0;
        for parameter in positional.chain(named) {
            count += 1;
            self.parameter(*parameter);
        }
        for default in defaults.iter().chain(keyword_defaults.iter().flatten()) {
            self.add(1);
            self.visit(*default, COMMA);
        }
        self.add(3 * usize::from(!only.is_empty()));
        if arguments.vararg.is_some() || !named.is_empty() {
            count += 1;
            self.add(1);
        }
        if let Some(vararg) = arguments.vararg {
            self.parameter(vararg);
        }
        if let Some(kwarg) = arguments.kwarg {
            count += 1;
            self.add(2);
            self.parameter(kwarg);
        }
        if count > 0 {
            self.add(1 + 2 * (count - 1));
        }
    }

    fn parameter(&mut self, parameter: NodeId) {
        if let NodeKind::Arg(Arg { arg, .. }) = self.ast.kind(parameter) {
            self.add(line_width::of(&self.ast.identifier(*arg)));
        }
    }
}

fn binary(op: Operator) -> (usize, u8) {
    match op {
        Operator::Add | Operator::Sub => (1, 47),
        Operator::Mult | Operator::MatMult | Operator::Div | Operator::Mod => (1, 49),
        Operator::FloorDiv => (2, 49),
        Operator::Pow => (2, 55),
        Operator::LShift | Operator::RShift => (2, 45),
        Operator::BitOr => (1, 39),
        Operator::BitXor => (1, 41),
        Operator::BitAnd => (1, 43),
    }
}

fn constant(ast: &Ast, node: NodeId) -> usize {
    let text = ast.text(ast.range(node));
    match ast.constant(node) {
        Some(Constant::Text(value)) => {
            string(ast, node, value.chars().map(character_width), &value)
        }
        Some(Constant::Bytes(value)) => {
            let chars: String = value.iter().copied().map(char::from).collect();
            string(ast, node, value.iter().copied().map(byte_width), &chars)
        }
        Some(Constant::Integer(value)) => value
            .small()
            .map_or(text.len(), |small| small.to_string().len()),
        Some(Constant::Float(value)) => float(value).len(),
        Some(Constant::Imaginary(value)) => value.to_string().len() + 1,
        Some(Constant::Bool(true) | Constant::None) => 4,
        Some(Constant::Bool(false)) => 5,
        Some(Constant::Ellipsis) => 3,
        None => line_width::of(text),
    }
}

fn float(value: f64) -> String {
    if value.is_infinite() {
        return "1e309".to_owned();
    }
    let scientific = format!("{value:e}");
    let Some((significand, exponent)) = scientific.split_once('e') else {
        return scientific;
    };
    let exponent = exponent.parse::<i32>().unwrap_or_default();
    if (-4..16).contains(&exponent) {
        let plain = value.to_string();
        if plain.contains('.') {
            plain
        } else {
            format!("{plain}.0")
        }
    } else {
        format!("{significand}e{exponent:+03}")
    }
}

fn parts(ast: &Ast, node: NodeId) -> usize {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let mut depth = 0_usize;
    let mut start = range.start;
    let mut widths = Vec::new();
    for token in tokens[first..]
        .iter()
        .take_while(|token| token.range.start < range.end)
    {
        let is_opening = matches!(
            token.kind,
            TokenKind::FstringStart | TokenKind::TstringStart
        );
        let is_closing = matches!(token.kind, TokenKind::FstringEnd | TokenKind::TstringEnd);
        if is_opening {
            if depth == 0 {
                start = token.range.start;
            }
            depth += 1;
        } else if is_closing {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                widths.push(line_width::of(ast.text(TextRange {
                    start,
                    end: token.range.end,
                })));
            }
        } else if depth == 0 && token.kind == TokenKind::String {
            widths.push(line_width::of(ast.text(token.range)));
        }
    }
    widths.iter().sum::<usize>() + widths.len().saturating_sub(1)
}

fn character_width(character: char) -> usize {
    match character {
        '\\' | '\t' | '\r' | '\n' => 2,
        character if character.is_control() && u32::from(character) < 0x100 => 4,
        character => line_width::of_char(character),
    }
}

fn byte_width(byte: u8) -> usize {
    match byte {
        b'\\' | b'\t' | b'\r' | b'\n' => 2,
        0x20..0x7F => 1,
        _ => 4,
    }
}

fn string(ast: &Ast, node: NodeId, body: impl Iterator<Item = usize>, value: &str) -> usize {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let mut strings = tokens[first..]
        .iter()
        .take_while(|token| token.range.start < range.end)
        .filter(|token| token.kind == TokenKind::String);
    let (Some(token), None) = (strings.next(), strings.next()) else {
        return parts(ast, node);
    };
    let source = ast.text(token.range);
    let quote_at = source.find(['"', '\'']).unwrap_or_default();
    let (prefix, quoted) = source.split_at(quote_at);
    if prefix.contains(['r', 'R']) {
        return line_width::of(source);
    }
    let delimiters = if quoted.starts_with("\"\"\"") || quoted.starts_with("'''") {
        6
    } else {
        2
    };
    let singles = value.matches('\'').count();
    let doubles = value.matches('"').count();
    let escaped_quotes = singles.min(doubles);
    let body: usize = body.sum();
    prefix.len() + delimiters + body + escaped_quotes
}
