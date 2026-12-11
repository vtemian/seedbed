mod action;
mod expression;
mod statement;

use alloc::vec::Vec;

use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use crate::tree::{Node, NodeId, Tree};

const MAX_DEPTH: usize = 6000;

struct Parser {
    tokens: Vec<Token>,
    nodes: Vec<Node>,
    memo: Vec<MemoRow>,
}

struct Hit<T> {
    value: T,
    end: usize,
}

type Step<T> = Result<(Parser, Option<Hit<T>>), ParseError>;

struct Sequence {
    items: Vec<NodeId>,
    end: usize,
}

#[derive(Clone, Copy)]
enum Memo {
    Unknown,
    NoMatch,
    Matched { node: NodeId, end: usize },
}

#[derive(Clone, Copy)]
enum Memoized {
    SimpleStmt,
    StarExpression,
    Expression,
    Disjunction,
    Conjunction,
    Inversion,
    Factor,
    AwaitPrimary,
    BitwiseOr,
    BitwiseXor,
    BitwiseAnd,
    ShiftExpr,
    Sum,
    Term,
    Primary,
}

#[derive(Clone, Copy)]
struct MemoRow {
    simple_stmt: Memo,
    star_expression: Memo,
    expression: Memo,
    disjunction: Memo,
    conjunction: Memo,
    inversion: Memo,
    factor: Memo,
    await_primary: Memo,
    bitwise_or: Memo,
    bitwise_xor: Memo,
    bitwise_and: Memo,
    shift_expr: Memo,
    sum: Memo,
    term: Memo,
    primary: Memo,
}

#[derive(Clone, Copy)]
enum Separated {
    CommaStarExpression,
    OrConjunction,
    AndInversion,
    SemiSimpleStmt,
}

pub fn parse(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError> {
    let significant = significant_tokens(tokens);
    let memo = empty_memo(significant.len());
    let state = Parser {
        tokens: significant,
        nodes: Vec::new(),
        memo,
    };
    let (state, found) = statement::parse_file(source, state, 0, MAX_DEPTH)?;
    match found {
        Some(hit) => Ok(Tree {
            nodes: state.nodes,
            root: hit.value,
        }),
        None => Err(ParseError::InvalidSyntax),
    }
}

fn is_significant(kind: TokenKind) -> bool {
    kind != TokenKind::Comment && kind != TokenKind::NonLogicalNewline
}

fn significant_tokens(tokens: &[Token]) -> Vec<Token> {
    let mut kept = Vec::new();
    let mut index = 0;
    while index < tokens.len() {
        if is_significant(tokens[index].kind) {
            kept.push(tokens[index]);
        }
        index += 1;
    }
    kept
}

fn empty_row() -> MemoRow {
    MemoRow {
        simple_stmt: Memo::Unknown,
        star_expression: Memo::Unknown,
        expression: Memo::Unknown,
        disjunction: Memo::Unknown,
        conjunction: Memo::Unknown,
        inversion: Memo::Unknown,
        factor: Memo::Unknown,
        await_primary: Memo::Unknown,
        bitwise_or: Memo::Unknown,
        bitwise_xor: Memo::Unknown,
        bitwise_and: Memo::Unknown,
        shift_expr: Memo::Unknown,
        sum: Memo::Unknown,
        term: Memo::Unknown,
        primary: Memo::Unknown,
    }
}

fn empty_memo(count: usize) -> Vec<MemoRow> {
    let mut rows = Vec::new();
    while rows.len() < count {
        rows.push(empty_row());
    }
    rows
}

fn at(state: &Parser, pos: usize, kind: TokenKind) -> bool {
    pos < state.tokens.len() && state.tokens[pos].kind == kind
}

fn optional(state: &Parser, pos: usize, kind: TokenKind) -> usize {
    if at(state, pos, kind) { pos + 1 } else { pos }
}

fn same_text(source: &[u8], range: TextRange, word: &[u8]) -> bool {
    if range.end < range.start || range.end > source.len() || range.end - range.start != word.len()
    {
        return false;
    }
    let mut index = 0;
    while index < word.len() {
        if source[range.start + index] != word[index] {
            return false;
        }
        index += 1;
    }
    true
}

fn at_soft_keyword(source: &[u8], state: &Parser, pos: usize, word: &[u8]) -> bool {
    at(state, pos, TokenKind::Name) && same_text(source, state.tokens[pos].range, word)
}

fn start_offset(state: &Parser, pos: usize) -> usize {
    if pos < state.tokens.len() {
        state.tokens[pos].range.start
    } else {
        0
    }
}

fn end_offset(state: &Parser, start: usize, end: usize) -> usize {
    if start < end && end <= state.tokens.len() {
        state.tokens[end - 1].range.end
    } else {
        start_offset(state, start)
    }
}

fn descend(state: &Parser, pos: usize, budget: usize) -> Result<usize, ParseError> {
    if budget == 0 {
        Err(ParseError::TooDeep {
            offset: start_offset(state, pos),
        })
    } else {
        Ok(budget - 1)
    }
}

#[expect(
    clippy::unnecessary_wraps,
    reason = "every rule returns a Step, and so do the helpers that build one"
)]
fn no_match<T>(state: Parser) -> Step<T> {
    Ok((state, None))
}

fn not_yet<T>(state: Parser) -> Step<T> {
    no_match(state)
}

#[expect(
    clippy::unnecessary_wraps,
    reason = "every rule returns a Step, and so do the helpers that build one"
)]
fn matched<T>(state: Parser, value: T, end: usize) -> Step<T> {
    Ok((state, Some(Hit { value, end })))
}

fn row_get(row: MemoRow, rule: Memoized) -> Memo {
    match rule {
        Memoized::SimpleStmt => row.simple_stmt,
        Memoized::StarExpression => row.star_expression,
        Memoized::Expression => row.expression,
        Memoized::Disjunction => row.disjunction,
        Memoized::Conjunction => row.conjunction,
        Memoized::Inversion => row.inversion,
        Memoized::Factor => row.factor,
        Memoized::AwaitPrimary => row.await_primary,
        Memoized::BitwiseOr => row.bitwise_or,
        Memoized::BitwiseXor => row.bitwise_xor,
        Memoized::BitwiseAnd => row.bitwise_and,
        Memoized::ShiftExpr => row.shift_expr,
        Memoized::Sum => row.sum,
        Memoized::Term => row.term,
        Memoized::Primary => row.primary,
    }
}

fn row_put(row: MemoRow, rule: Memoized, entry: Memo) -> MemoRow {
    let mut row = row;
    match rule {
        Memoized::SimpleStmt => row.simple_stmt = entry,
        Memoized::StarExpression => row.star_expression = entry,
        Memoized::Expression => row.expression = entry,
        Memoized::Disjunction => row.disjunction = entry,
        Memoized::Conjunction => row.conjunction = entry,
        Memoized::Inversion => row.inversion = entry,
        Memoized::Factor => row.factor = entry,
        Memoized::AwaitPrimary => row.await_primary = entry,
        Memoized::BitwiseOr => row.bitwise_or = entry,
        Memoized::BitwiseXor => row.bitwise_xor = entry,
        Memoized::BitwiseAnd => row.bitwise_and = entry,
        Memoized::ShiftExpr => row.shift_expr = entry,
        Memoized::Sum => row.sum = entry,
        Memoized::Term => row.term = entry,
        Memoized::Primary => row.primary = entry,
    }
    row
}

fn memo_get(state: &Parser, pos: usize, rule: Memoized) -> Memo {
    if pos < state.memo.len() {
        row_get(state.memo[pos], rule)
    } else {
        Memo::Unknown
    }
}

fn memo_put(state: Parser, pos: usize, rule: Memoized, entry: Memo) -> Parser {
    let mut state = state;
    if pos < state.memo.len() {
        state.memo[pos] = row_put(state.memo[pos], rule, entry);
    }
    state
}

fn remember(state: Parser, pos: usize, rule: Memoized, found: Option<Hit<NodeId>>) -> Step<NodeId> {
    let Some(hit) = found else {
        let state = memo_put(state, pos, rule, Memo::NoMatch);
        return no_match(state);
    };
    let entry = Memo::Matched {
        node: hit.value,
        end: hit.end,
    };
    let state = memo_put(state, pos, rule, entry);
    matched(state, hit.value, hit.end)
}

fn memo_found(state: Parser, entry: Memo) -> Step<NodeId> {
    match entry {
        Memo::Matched { node, end } => matched(state, node, end),
        Memo::NoMatch | Memo::Unknown => no_match(state),
    }
}

fn memoized(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match memo_get(&state, pos, rule) {
        Memo::Unknown => {
            let (state, found) = parse_raw(source, state, pos, budget, rule)?;
            remember(state, pos, rule, found)
        }
        entry @ (Memo::NoMatch | Memo::Matched { .. }) => memo_found(state, entry),
    }
}

fn left_recursive(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match memo_get(&state, pos, rule) {
        Memo::Unknown => grow(source, state, pos, budget, rule),
        entry @ (Memo::NoMatch | Memo::Matched { .. }) => memo_found(state, entry),
    }
}

fn grow(source: &[u8], state: Parser, pos: usize, budget: usize, rule: Memoized) -> Step<NodeId> {
    let mut state = state;
    let mut best = Memo::NoMatch;
    let mut best_end = pos;
    loop {
        state = memo_put(state, pos, rule, best);
        let (next, found) = parse_raw(source, state, pos, budget, rule)?;
        state = next;
        match found {
            Some(hit) if hit.end > best_end => {
                best = Memo::Matched {
                    node: hit.value,
                    end: hit.end,
                };
                best_end = hit.end;
            }
            Some(_) | None => return memo_found(state, best),
        }
    }
}

fn parse_raw(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match rule {
        Memoized::SimpleStmt => statement::simple_stmt_raw(source, state, pos, budget),
        Memoized::StarExpression => expression::star_expression_raw(source, state, pos, budget),
        Memoized::Expression => expression::expression_raw(source, state, pos, budget),
        Memoized::Disjunction => expression::disjunction_raw(source, state, pos, budget),
        Memoized::Conjunction => expression::conjunction_raw(source, state, pos, budget),
        Memoized::Inversion => expression::inversion_raw(source, state, pos, budget),
        Memoized::Factor => expression::factor_raw(source, state, pos, budget),
        Memoized::AwaitPrimary => expression::await_primary_raw(source, state, pos, budget),
        Memoized::BitwiseOr => expression::bitwise_or_raw(source, state, pos, budget),
        Memoized::BitwiseXor => expression::bitwise_xor_raw(source, state, pos, budget),
        Memoized::BitwiseAnd => expression::bitwise_and_raw(source, state, pos, budget),
        Memoized::ShiftExpr => expression::shift_expr_raw(source, state, pos, budget),
        Memoized::Sum => expression::sum_raw(source, state, pos, budget),
        Memoized::Term => expression::term_raw(source, state, pos, budget),
        Memoized::Primary => expression::primary_raw(source, state, pos, budget),
    }
}

fn separator(which: Separated) -> TokenKind {
    match which {
        Separated::CommaStarExpression => TokenKind::Comma,
        Separated::OrConjunction => TokenKind::KwOr,
        Separated::AndInversion => TokenKind::KwAnd,
        Separated::SemiSimpleStmt => TokenKind::Semi,
    }
}

fn separated_item(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
    which: Separated,
) -> Step<NodeId> {
    if !at(&state, pos, separator(which)) {
        return no_match(state);
    }
    let next = pos + 1;
    match which {
        Separated::CommaStarExpression => {
            expression::parse_star_expression(source, state, next, budget)
        }
        Separated::OrConjunction => expression::parse_conjunction(source, state, next, budget),
        Separated::AndInversion => expression::parse_inversion(source, state, next, budget),
        Separated::SemiSimpleStmt => statement::parse_simple_stmt(source, state, next, budget),
    }
}

fn first_item(value: NodeId, end: usize) -> Sequence {
    Sequence {
        items: action::singleton_seq(value),
        end,
    }
}

fn repeat_separated(
    source: &[u8],
    state: Parser,
    budget: usize,
    which: Separated,
    sequence: Sequence,
) -> Result<(Parser, Sequence), ParseError> {
    let mut state = state;
    let mut sequence = sequence;
    loop {
        let (next, found) = separated_item(source, state, sequence.end, budget, which)?;
        state = next;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok((state, sequence)),
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::parse;
    use crate::error::ParseError;
    use crate::lexer::tokenize;
    use crate::tree::{
        BoolOperator, CmpOperator, Constant, ExprContext, NodeId, NodeKind, Operator, Tree,
        UnaryOperator,
    };

    fn dump(source: &str) -> String {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return String::from("lex error");
        };
        match parse(source.as_bytes(), &tokens) {
            Ok(parsed) => render(source, &parsed, parsed.root),
            Err(ParseError::InvalidSyntax) => String::from("invalid syntax"),
            Err(ParseError::TooDeep { .. }) => String::from("too deep"),
            Err(ParseError::TooLarge) => String::from("too large"),
        }
    }

    fn list(source: &str, parsed: &Tree, ids: &[NodeId]) -> String {
        let items: Vec<String> = ids.iter().map(|id| render(source, parsed, *id)).collect();
        format!("[{}]", items.join(", "))
    }

    fn context(ctx: ExprContext) -> &'static str {
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
        }
    }

    fn operator(op: Operator) -> &'static str {
        match op {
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

    fn unary(op: UnaryOperator) -> &'static str {
        match op {
            UnaryOperator::Invert => "Invert",
            UnaryOperator::Not => "Not",
            UnaryOperator::UAdd => "UAdd",
            UnaryOperator::USub => "USub",
        }
    }

    fn comparison(op: CmpOperator) -> &'static str {
        match op {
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

    fn constant(source: &str, value: Constant, start: usize, end: usize) -> String {
        match value {
            Constant::True => String::from("True"),
            Constant::False => String::from("False"),
            Constant::None => String::from("None"),
            Constant::Ellipsis => String::from("Ellipsis"),
            Constant::Number => String::from(&source[start..end]),
        }
    }

    fn render(source: &str, parsed: &Tree, id: NodeId) -> String {
        let node = &parsed.nodes[usize::try_from(id.0).unwrap()];
        let (start, end) = (node.range.start, node.range.end);
        let shown = match &node.kind {
            NodeKind::Module { body } => return format!("Module({})", list(source, parsed, body)),
            NodeKind::Expr { value } => format!("Expr({})", render(source, parsed, *value)),
            NodeKind::Pass => String::from("Pass"),
            NodeKind::BoolOp { op, values } => {
                let op = match op {
                    BoolOperator::And => "And",
                    BoolOperator::Or => "Or",
                };
                format!("BoolOp({op}, {})", list(source, parsed, values))
            }
            NodeKind::NamedExpr { target, value } => format!(
                "NamedExpr({}, {})",
                render(source, parsed, *target),
                render(source, parsed, *value)
            ),
            NodeKind::BinOp { left, op, right } => format!(
                "BinOp({}, {}, {})",
                render(source, parsed, *left),
                operator(*op),
                render(source, parsed, *right)
            ),
            NodeKind::UnaryOp { op, operand } => {
                format!(
                    "UnaryOp({}, {})",
                    unary(*op),
                    render(source, parsed, *operand)
                )
            }
            NodeKind::IfExp { test, body, orelse } => format!(
                "IfExp({}, {}, {})",
                render(source, parsed, *test),
                render(source, parsed, *body),
                render(source, parsed, *orelse)
            ),
            NodeKind::Await { value } => format!("Await({})", render(source, parsed, *value)),
            NodeKind::Compare {
                left,
                ops,
                comparators,
            } => {
                let ops: Vec<&str> = ops.iter().map(|op| comparison(*op)).collect();
                format!(
                    "Compare({}, [{}], {})",
                    render(source, parsed, *left),
                    ops.join(", "),
                    list(source, parsed, comparators)
                )
            }
            NodeKind::Call {
                func,
                args,
                keywords,
            } => format!(
                "Call({}, {}, {})",
                render(source, parsed, *func),
                list(source, parsed, args),
                list(source, parsed, keywords)
            ),
            NodeKind::Constant { value } => {
                format!("Constant({})", constant(source, *value, start, end))
            }
            NodeKind::Attribute { value, attr, ctx } => format!(
                "Attribute({}, {}, {})",
                render(source, parsed, *value),
                &source[attr.start..attr.end],
                context(*ctx)
            ),
            NodeKind::Subscript { value, slice, ctx } => format!(
                "Subscript({}, {}, {})",
                render(source, parsed, *value),
                render(source, parsed, *slice),
                context(*ctx)
            ),
            NodeKind::Starred { value, ctx } => format!(
                "Starred({}, {})",
                render(source, parsed, *value),
                context(*ctx)
            ),
            NodeKind::Name { ctx } => format!("Name({}, {})", &source[start..end], context(*ctx)),
            NodeKind::Tuple { elts, ctx } => {
                format!("Tuple({}, {})", list(source, parsed, elts), context(*ctx))
            }
        };
        format!("{shown}@{start}..{end}")
    }

    fn nested(depth: usize) -> String {
        format!("{}x{}\n", "(".repeat(depth), ")".repeat(depth))
    }

    fn dump_on_large_stack(source: String) -> String {
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || dump(&source))
            .unwrap()
            .join()
            .unwrap()
    }

    #[test]
    fn pass_statement() {
        assert_eq!(dump("pass"), "Module([Pass@0..4])");
    }

    #[test]
    fn name_expression() {
        assert_eq!(dump("x"), "Module([Expr(Name(x, Load)@0..1)@0..1])");
    }

    #[test]
    fn product_binds_tighter_than_sum() {
        assert_eq!(
            dump("1 + 2 * 3"),
            "Module([Expr(BinOp(Constant(1)@0..1, Add, BinOp(Constant(2)@4..5, Mult, Constant(3)@8..9)@4..9)@0..9)@0..9])"
        );
    }

    #[test]
    fn subtraction_is_left_associative() {
        assert_eq!(
            dump("a - b - c"),
            "Module([Expr(BinOp(BinOp(Name(a, Load)@0..1, Sub, Name(b, Load)@4..5)@0..5, Sub, Name(c, Load)@8..9)@0..9)@0..9])"
        );
    }

    #[test]
    fn unary_minus() {
        assert_eq!(
            dump("-x"),
            "Module([Expr(UnaryOp(USub, Name(x, Load)@1..2)@0..2)@0..2])"
        );
    }

    #[test]
    fn power_is_right_associative() {
        assert_eq!(
            dump("2 ** 3 ** 2"),
            "Module([Expr(BinOp(Constant(2)@0..1, Pow, BinOp(Constant(3)@5..6, Pow, Constant(2)@10..11)@5..11)@0..11)@0..11])"
        );
    }

    #[test]
    fn bitwise_and_binds_tighter_than_or() {
        assert_eq!(
            dump("a | b & c"),
            "Module([Expr(BinOp(Name(a, Load)@0..1, BitOr, BinOp(Name(b, Load)@4..5, BitAnd, Name(c, Load)@8..9)@4..9)@0..9)@0..9])"
        );
    }

    #[test]
    fn empty_file_is_an_empty_module() {
        assert_eq!(dump(""), "Module([])");
    }

    #[test]
    fn sum_without_right_operand_is_refused() {
        assert_eq!(dump("1 +"), "invalid syntax");
    }

    #[test]
    fn two_names_in_a_row_are_refused() {
        assert_eq!(dump("a b"), "invalid syntax");
    }

    #[test]
    fn two_pass_statements_without_separator_are_refused() {
        assert_eq!(dump("pass pass"), "invalid syntax");
    }

    #[test]
    fn parentheses_group_without_changing_the_inner_range() {
        assert_eq!(
            dump("(a + b) * c"),
            "Module([Expr(BinOp(BinOp(Name(a, Load)@1..2, Add, Name(b, Load)@5..6)@1..6, Mult, Name(c, Load)@10..11)@0..11)@0..11])"
        );
    }

    #[test]
    fn not_binds_tighter_than_and_than_or() {
        assert_eq!(
            dump("not a and b or c"),
            "Module([Expr(BoolOp(Or, [BoolOp(And, [UnaryOp(Not, Name(a, Load)@4..5)@0..5, Name(b, Load)@10..11])@0..11, Name(c, Load)@15..16])@0..16)@0..16])"
        );
    }

    #[test]
    fn conditional_expression() {
        assert_eq!(
            dump("a if b else c"),
            "Module([Expr(IfExp(Name(b, Load)@5..6, Name(a, Load)@0..1, Name(c, Load)@12..13)@0..13)@0..13])"
        );
    }

    #[test]
    fn assignment_expression_stores_its_target() {
        assert_eq!(
            dump("(y := 1)"),
            "Module([Expr(NamedExpr(Name(y, Store)@1..2, Constant(1)@6..7)@1..7)@0..8])"
        );
    }

    #[test]
    fn attribute_chain_is_left_recursive() {
        assert_eq!(
            dump("a.b.c"),
            "Module([Expr(Attribute(Attribute(Name(a, Load)@0..1, b, Load)@0..3, c, Load)@0..5)@0..5])"
        );
    }

    #[test]
    fn call_without_arguments() {
        assert_eq!(
            dump("f()"),
            "Module([Expr(Call(Name(f, Load)@0..1, [], [])@0..3)@0..3])"
        );
    }

    #[test]
    fn await_expression() {
        assert_eq!(
            dump("await x"),
            "Module([Expr(Await(Name(x, Load)@6..7)@0..7)@0..7])"
        );
    }

    #[test]
    fn starred_element_in_a_tuple() {
        assert_eq!(
            dump("*a, b"),
            "Module([Expr(Tuple([Starred(Name(a, Load)@1..2, Load)@0..2, Name(b, Load)@4..5], Load)@0..5)@0..5])"
        );
    }

    #[test]
    fn trailing_comma_makes_a_tuple() {
        assert_eq!(
            dump("x,"),
            "Module([Expr(Tuple([Name(x, Load)@0..1], Load)@0..2)@0..2])"
        );
    }

    #[test]
    fn semicolons_separate_statements() {
        assert_eq!(
            dump("a; b;\n"),
            "Module([Expr(Name(a, Load)@0..1)@0..1, Expr(Name(b, Load)@3..4)@3..4])"
        );
    }

    #[test]
    fn operator_precedence_ladder() {
        assert_eq!(
            dump("~x << 1 >> 2 ^ 3 % 4 // 5 @ 6"),
            "Module([Expr(BinOp(BinOp(BinOp(UnaryOp(Invert, Name(x, Load)@1..2)@0..2, LShift, Constant(1)@6..7)@0..7, RShift, Constant(2)@11..12)@0..12, BitXor, BinOp(BinOp(BinOp(Constant(3)@15..16, Mod, Constant(4)@19..20)@15..20, FloorDiv, Constant(5)@24..25)@15..25, MatMult, Constant(6)@28..29)@15..29)@0..29)@0..29])"
        );
    }

    #[test]
    fn true_is_a_constant() {
        assert_eq!(dump("True"), "Module([Expr(Constant(True)@0..4)@0..4])");
    }

    #[test]
    fn none_is_a_constant() {
        assert_eq!(dump("None"), "Module([Expr(Constant(None)@0..4)@0..4])");
    }

    #[test]
    fn ellipsis_is_a_constant() {
        assert_eq!(dump("..."), "Module([Expr(Constant(Ellipsis)@0..3)@0..3])");
    }

    #[test]
    fn moderate_nesting_is_accepted() {
        assert_eq!(
            dump_on_large_stack(nested(50)),
            "Module([Expr(Name(x, Load)@50..51)@0..101])"
        );
    }

    #[test]
    fn nesting_past_the_depth_limit_is_refused() {
        assert_eq!(dump_on_large_stack(nested(1000)), "too deep");
    }
}
