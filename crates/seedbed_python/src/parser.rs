pub(crate) mod action;
mod argument;
mod compound;
mod comprehension;
mod definition;
pub mod dispatch;
mod display;
mod expression;
mod import;
mod lambda;
mod parameter;
mod pattern;
mod statement;
mod string;
mod target;
mod type_param;

use alloc::vec::Vec;

use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use crate::tree::{CmpOperator, NodeId, Operator, Tree};
use dispatch::Rule;

const MAX_DEPTH: usize = 1200;
const MAX_TOKENS: usize = 1_431_655_765;

struct Parser {
    tokens: Vec<Token>,
    openers: Vec<usize>,
    arena: Tree,
    memo: MemoTable,
    patterns: bool,
}

struct Hit<T> {
    value: T,
    end: usize,
}

type Step<T> = Result<Option<Hit<T>>, ParseError>;

pub struct NameDefaultPair {
    pub arg: NodeId,
    pub value: Option<NodeId>,
}

pub struct SlashWithDefault {
    pub plain_names: Vec<NodeId>,
    pub names_with_defaults: Vec<NameDefaultPair>,
}

pub struct StarEtc {
    pub vararg: Option<NodeId>,
    pub kwonlyargs: Vec<NameDefaultPair>,
    pub kwarg: Option<NodeId>,
}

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
    Primary,
    Expression,
    Disjunction,
    BitwiseOr,
    Strings,
    SimpleStmt,
    StarExpression,
    StarTarget,
    TargetWithStarAtom,
    TPrimary,
    DelTarget,
    DottedName,
    ClosedPattern,
    Attr,
}

#[derive(Clone, Copy)]
struct MemoSlot {
    node: NodeId,
    end: u32,
}

const END_LIMIT: u32 = u32::MAX - 1;
const SPILL: u32 = 2_147_483_648;
const TAG: u32 = 1_073_741_824;
const RADIX: u32 = 1024;
const NODE_LIMIT: u32 = (SPILL - 2) / RADIX;
const EMPTY_SLOT: MemoSlot = MemoSlot {
    node: NodeId(0),
    end: 0,
};

#[derive(Clone, Copy)]
struct MemoRow {
    primary: u32,
    saved: u32,
}

struct ExtraRow {
    slots: [MemoSlot; 14],
}

struct MemoTable {
    rows: Vec<MemoRow>,
    extra: Vec<ExtraRow>,
}

#[derive(Clone, Copy)]
enum Separated {
    CommaStarExpression,
    CommaExpression,
    OrConjunction,
    AndInversion,
    SemiSimpleStmt,
    CommaSliceOrStarred,
    CommaArgument,
    CommaDottedAsName,
    CommaImportFromAsName,
    CommaWithItem,
    CommaTypeParam,
    VbarClosedPattern,
}

pub enum RuleValue {
    Node(NodeId),
    Nodes(Vec<NodeId>),
    Comparison(CmpOperator, NodeId),
    Arguments(Vec<NodeId>, Vec<NodeId>),
    Pair(Option<NodeId>, NodeId),
    Pairs(Vec<Option<NodeId>>, Vec<NodeId>),
    Parameter(NameDefaultPair),
    SlashDefaults(SlashWithDefault),
    StarParameters(StarEtc),
    Lookahead,
    Operator(Operator),
}

pub struct RuleMatch {
    pub tree: Tree,
    pub value: RuleValue,
    pub end: usize,
}

fn start_parser(tokens: &[Token]) -> Result<Parser, ParseError> {
    start_significant(significant_tokens(tokens))
}

fn start_significant(significant: Vec<Token>) -> Result<Parser, ParseError> {
    if significant.len() > MAX_TOKENS {
        return Err(ParseError::TooLarge);
    }
    if !ends_with_end_of_file(&significant) {
        return Err(ParseError::InvalidSyntax { offset: 0 });
    }
    let count = significant.len();
    let memo = empty_memo(count);
    Ok(Parser {
        tokens: significant,
        openers: Vec::new(),
        arena: Tree {
            nodes: Vec::with_capacity(count + count / 8),
            lists: Vec::new(),
            identifiers: Vec::new(),
            optional_lists: Vec::new(),
            cmp_operators: Vec::new(),
            root: NodeId(0),
        },
        memo,
        patterns: false,
    })
}

pub fn parse(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError> {
    let (tree, _) = parse_tracked(source, tokens)?;
    Ok(tree)
}

pub(crate) fn parse_tracked(source: &[u8], tokens: &[Token]) -> Result<(Tree, bool), ParseError> {
    let (tree, scan, _) = parse_significant(source, significant_tokens(tokens))?;
    Ok((tree, scan))
}

pub(crate) fn parse_significant(
    source: &[u8],
    significant: Vec<Token>,
) -> Result<(Tree, bool, Vec<Token>), ParseError> {
    let mut state = start_significant(significant)?;
    let found = statement::parse_file(source, &mut state, 0, MAX_DEPTH)?;
    match found {
        Some(hit) => {
            let mut arena = state.arena;
            arena.root = hit.value;
            Ok((arena, state.patterns, state.tokens))
        }
        None => Err(refusal(source, &mut state)?),
    }
}

fn refusal(source: &[u8], state: &mut Parser) -> Result<ParseError, ParseError> {
    let found = statement::parse_statements(source, state, 0, MAX_DEPTH)?;
    let consumed = match found {
        Some(hit) => hit.end,
        None => 0,
    };
    Ok(ParseError::InvalidSyntax {
        offset: start_offset(state, consumed),
    })
}

pub fn parse_rule(
    source: &[u8],
    tokens: &[Token],
    rule: Rule,
) -> Result<Option<RuleMatch>, ParseError> {
    let mut state = start_parser(tokens)?;
    let found = rule.parse(source, &mut state, 0, MAX_DEPTH)?;
    match found {
        Some(hit) => {
            let end = end_offset(&state, 0, hit.end);
            Ok(Some(RuleMatch {
                tree: state.arena,
                value: hit.value,
                end,
            }))
        }
        None => Ok(None),
    }
}

fn from_node(step: Step<NodeId>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Node(hit.value), hit.end),
        None => no_match(),
    }
}

fn from_lookahead(step: Step<()>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Lookahead, hit.end),
        None => no_match(),
    }
}

fn from_operator(step: Step<Operator>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Operator(hit.value), hit.end),
        None => no_match(),
    }
}

fn from_nodes(step: Step<Vec<NodeId>>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Nodes(hit.value), hit.end),
        None => no_match(),
    }
}

fn from_comparison(step: Step<(CmpOperator, NodeId)>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Comparison(hit.value.0, hit.value.1), hit.end),
        None => no_match(),
    }
}

fn from_arguments(step: Step<(Vec<NodeId>, Vec<NodeId>)>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Arguments(hit.value.0, hit.value.1), hit.end),
        None => no_match(),
    }
}

fn from_pair(step: Step<(Option<NodeId>, NodeId)>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Pair(hit.value.0, hit.value.1), hit.end),
        None => no_match(),
    }
}

fn from_pairs(step: Step<(Vec<Option<NodeId>>, Vec<NodeId>)>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Pairs(hit.value.0, hit.value.1), hit.end),
        None => no_match(),
    }
}

fn from_parameter(step: Step<NameDefaultPair>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::Parameter(hit.value), hit.end),
        None => no_match(),
    }
}

fn from_slash_defaults(step: Step<SlashWithDefault>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::SlashDefaults(hit.value), hit.end),
        None => no_match(),
    }
}

fn from_star_parameters(step: Step<StarEtc>) -> Step<RuleValue> {
    match step? {
        Some(hit) => matched(RuleValue::StarParameters(hit.value), hit.end),
        None => no_match(),
    }
}

pub(crate) fn is_significant(kind: TokenKind) -> bool {
    kind != TokenKind::Comment
        && kind != TokenKind::NonLogicalNewline
        && kind != TokenKind::ByteOrderMark
}

fn ends_with_end_of_file(tokens: &[Token]) -> bool {
    let count = tokens.len();
    count > 0 && tokens[count - 1].kind == TokenKind::EndOfFile
}

fn significant_tokens(tokens: &[Token]) -> Vec<Token> {
    append_significant(tokens, Vec::with_capacity(tokens.len()))
}

pub(crate) fn append_significant(tokens: &[Token], mut kept: Vec<Token>) -> Vec<Token> {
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
        primary: 0,
        saved: 0,
    }
}

fn empty_memo(count: usize) -> MemoTable {
    MemoTable {
        rows: alloc::vec![empty_row(); count],
        extra: Vec::with_capacity(count / 8),
    }
}

fn cannot_start_expression(state: &Parser, pos: usize, budget: usize) -> bool {
    if budget <= 32 || pos >= state.tokens.len() {
        return false;
    }
    !matches!(
        state.tokens[pos].kind,
        TokenKind::Name
            | TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::KwNone
            | TokenKind::String
            | TokenKind::FstringStart
            | TokenKind::TstringStart
            | TokenKind::Number
            | TokenKind::Lpar
            | TokenKind::Lsqb
            | TokenKind::Lbrace
            | TokenKind::Ellipsis
            | TokenKind::KwLambda
            | TokenKind::KwNot
            | TokenKind::KwAwait
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Tilde
            | TokenKind::Star
    )
}

fn at(state: &Parser, pos: usize, kind: TokenKind) -> bool {
    pos < state.tokens.len() && state.tokens[pos].kind == kind
}

#[inline]
fn token_at(state: &Parser, pos: usize) -> Token {
    state.tokens[pos]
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
    at(state, pos, TokenKind::Name) && same_text(source, token_at(state, pos).range, word)
}

fn start_offset(state: &Parser, pos: usize) -> usize {
    if pos < state.tokens.len() {
        token_at(state, pos).range.start
    } else {
        0
    }
}

fn end_offset(state: &Parser, start: usize, end: usize) -> usize {
    if start < end && end <= state.tokens.len() {
        token_at(state, end - 1).range.end
    } else {
        last_solid_end(state, end, start)
    }
}

fn is_layout(kind: TokenKind) -> bool {
    kind == TokenKind::EndOfFile
        || kind == TokenKind::Newline
        || kind == TokenKind::Indent
        || kind == TokenKind::Dedent
}

fn last_solid_end(state: &Parser, end: usize, start: usize) -> usize {
    let mut index = if end <= state.tokens.len() {
        end
    } else {
        state.tokens.len()
    };
    while index > 1 && is_layout(state.tokens[index - 1].kind) {
        index -= 1;
    }
    if index == 0 {
        start_offset(state, start)
    } else {
        token_at(state, index - 1).range.end
    }
}

fn forced(state: &Parser, pos: usize, kind: TokenKind) -> Result<usize, ParseError> {
    if at(state, pos, kind) {
        Ok(pos + 1)
    } else {
        Err(ParseError::InvalidSyntax {
            offset: start_offset(state, pos),
        })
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
fn no_match<T>() -> Step<T> {
    Ok(None)
}

#[expect(
    clippy::unnecessary_wraps,
    reason = "every rule returns a Step, and so do the helpers that build one"
)]
fn matched<T>(value: T, end: usize) -> Step<T> {
    Ok(Some(Hit { value, end }))
}

#[inline]
fn memo_index(rule: Memoized) -> usize {
    match rule {
        Memoized::Primary => 0,
        Memoized::Expression => 1,
        Memoized::Disjunction => 2,
        Memoized::BitwiseOr => 3,
        Memoized::Strings => 4,
        Memoized::SimpleStmt => 5,
        Memoized::StarExpression => 6,
        Memoized::StarTarget => 7,
        Memoized::TargetWithStarAtom => 8,
        Memoized::TPrimary => 9,
        Memoized::DelTarget => 10,
        Memoized::DottedName => 11,
        Memoized::ClosedPattern => 12,
        Memoized::Attr => 13,
    }
}

#[inline]
fn encode_memo(entry: Memo) -> MemoSlot {
    match entry {
        Memo::Unknown => EMPTY_SLOT,
        Memo::NoMatch => MemoSlot {
            node: NodeId(0),
            end: u32::MAX,
        },
        Memo::Matched { node, end } => match u32::try_from(end) {
            Ok(end) if end < END_LIMIT => MemoSlot { node, end: end + 1 },
            Ok(_) | Err(_) => EMPTY_SLOT,
        },
    }
}

#[inline]
fn decode_memo(slot: MemoSlot) -> Memo {
    match slot.end {
        0 => Memo::Unknown,
        u32::MAX => Memo::NoMatch,
        end => Memo::Matched {
            node: slot.node,
            end: action::widen(end - 1),
        },
    }
}

#[inline]
fn direct_code(pos: usize, entry: Memo) -> u32 {
    match entry {
        Memo::Unknown => 0,
        Memo::NoMatch => 1,
        Memo::Matched { node, end } => {
            if pos > MAX_TOKENS || node.0 >= NODE_LIMIT || end < pos {
                return SPILL;
            }
            match u32::try_from(end - pos) {
                Ok(length) if length < RADIX => node.0 * RADIX + length + 2,
                Ok(_) | Err(_) => SPILL,
            }
        }
    }
}

#[inline]
fn decode_direct(pos: usize, code: u32) -> Memo {
    if code >= 2 && pos <= MAX_TOKENS {
        let pair = code - 2;
        Memo::Matched {
            node: NodeId(pair / RADIX),
            end: pos + action::widen(pair % RADIX),
        }
    } else if code == 1 {
        Memo::NoMatch
    } else {
        Memo::Unknown
    }
}

#[inline]
fn memo_get(state: &Parser, pos: usize, rule: Memoized) -> Memo {
    let memo = &state.memo;
    if pos >= memo.rows.len() {
        return Memo::Unknown;
    }
    let row = memo.rows[pos];
    let index = memo_index(rule);
    if row.primary < SPILL {
        return match index {
            0 => decode_direct(pos, row.primary),
            1 if row.saved < SPILL => decode_direct(pos, row.saved % TAG),
            3 if row.saved >= TAG => decode_direct(pos, row.saved % TAG),
            _ => Memo::Unknown,
        };
    }
    let extra = action::widen(row.saved);
    if extra >= memo.extra.len() {
        return Memo::Unknown;
    }
    decode_memo(memo.extra[extra].slots[index])
}

#[inline]
fn write_direct(pos: usize, row: MemoRow, index: usize, entry: Memo) -> Option<MemoRow> {
    if row.primary >= SPILL {
        return None;
    }
    if index == 3 && row.saved == 0 {
        let code = direct_code(pos, entry);
        if code < TAG {
            return Some(MemoRow {
                saved: SPILL + code,
                ..row
            });
        }
        return None;
    }
    if index >= 2 {
        return None;
    }
    let code = direct_code(pos, entry);
    if code >= SPILL {
        return None;
    }
    if index == 0 {
        Some(MemoRow {
            primary: code,
            ..row
        })
    } else if code >= TAG {
        None
    } else if row.saved < TAG {
        Some(MemoRow { saved: code, ..row })
    } else if row.saved == SPILL + code {
        Some(MemoRow {
            saved: TAG + code,
            ..row
        })
    } else {
        None
    }
}

#[cold]
#[inline(never)]
fn promote(pos: usize, row: MemoRow) -> ExtraRow {
    let mut wide = ExtraRow {
        slots: [EMPTY_SLOT; 14],
    };
    wide.slots[0] = encode_memo(decode_direct(pos, row.primary));
    let saved = encode_memo(decode_direct(pos, row.saved % TAG));
    if row.saved < SPILL {
        wide.slots[1] = saved;
    }
    if row.saved >= TAG {
        wide.slots[3] = saved;
    }
    wide
}

#[inline]
fn extra_index(memo: &mut MemoTable, pos: usize) -> Option<usize> {
    let row = memo.rows[pos];
    if row.primary >= SPILL {
        return Some(action::widen(row.saved));
    }
    let index = memo.extra.len();
    let Ok(pointer) = u32::try_from(index) else {
        return None;
    };
    let wide = promote(pos, row);
    memo.extra.push(wide);
    memo.rows[pos] = MemoRow {
        primary: SPILL,
        saved: pointer,
    };
    Some(index)
}

#[expect(
    clippy::inline_always,
    reason = "specialize each memo write to the caller's rule"
)]
#[inline(always)]
fn memo_put(state: &mut Parser, pos: usize, rule: Memoized, entry: Memo) {
    let memo = &mut state.memo;
    if pos >= memo.rows.len() {
        return;
    }
    let index = memo_index(rule);
    let row = memo.rows[pos];
    if let Some(next) = write_direct(pos, row, index, entry) {
        memo.rows[pos] = next;
    } else if let Some(extra) = extra_index(memo, pos) {
        memo.extra[extra].slots[index] = encode_memo(entry);
    }
}

#[inline]
fn remember(
    state: &mut Parser,
    pos: usize,
    rule: Memoized,
    found: Option<Hit<NodeId>>,
) -> Step<NodeId> {
    let Some(hit) = found else {
        memo_put(state, pos, rule, Memo::NoMatch);
        return no_match();
    };
    let entry = Memo::Matched {
        node: hit.value,
        end: hit.end,
    };
    memo_put(state, pos, rule, entry);
    matched(hit.value, hit.end)
}

#[inline]
fn memo_found(entry: Memo) -> Step<NodeId> {
    match entry {
        Memo::Matched { node, end } => matched(node, end),
        Memo::NoMatch | Memo::Unknown => no_match(),
    }
}

#[expect(
    clippy::inline_always,
    reason = "specialize memo access for each caller's fixed rule"
)]
#[inline(always)]
fn memoized(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match memo_get(state, pos, rule) {
        Memo::Unknown => {
            let found = memo_dispatch(source, state, pos, budget, rule)?;
            remember(state, pos, rule, found)
        }
        entry @ (Memo::NoMatch | Memo::Matched { .. }) => memo_found(entry),
    }
}

#[expect(
    clippy::inline_always,
    reason = "specialize seed reads and growth for Primary and TPrimary"
)]
#[inline(always)]
fn left_recursive(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match memo_get(state, pos, rule) {
        Memo::Unknown => grow(source, state, pos, budget, rule),
        entry @ (Memo::NoMatch | Memo::Matched { .. }) => memo_found(entry),
    }
}

#[expect(
    clippy::inline_always,
    reason = "keep repeated seed writes specialized to one memo slot"
)]
#[inline(always)]
fn grow(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    let mut best = Memo::NoMatch;
    let mut best_end = pos;
    loop {
        memo_put(state, pos, rule, best);
        if stop_growth(state, rule, pos, best_end) {
            return memo_found(best);
        }
        let found = if best_end == pos && budget > 0 {
            first_round(source, state, pos, budget, rule)
        } else {
            memo_dispatch(source, state, pos, budget, rule)
        }?;
        match found {
            Some(hit) if hit.end > best_end => {
                best = Memo::Matched {
                    node: hit.value,
                    end: hit.end,
                };
                best_end = hit.end;
            }
            Some(_) | None => return memo_found(best),
        }
    }
}

fn first_round(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match rule {
        Memoized::Primary => expression::parse_atom(source, state, pos, budget),
        Memoized::TPrimary => target::t_primary_atom(source, state, pos, budget),
        Memoized::BitwiseOr
        | Memoized::SimpleStmt
        | Memoized::StarExpression
        | Memoized::Expression
        | Memoized::Disjunction
        | Memoized::Strings
        | Memoized::StarTarget
        | Memoized::TargetWithStarAtom
        | Memoized::DelTarget
        | Memoized::DottedName
        | Memoized::ClosedPattern
        | Memoized::Attr => memo_dispatch(source, state, pos, budget, rule),
    }
}

fn stop_growth(state: &Parser, rule: Memoized, pos: usize, end: usize) -> bool {
    if end == pos {
        return false;
    }
    match rule {
        Memoized::Primary => {
            !at(state, end, TokenKind::Dot)
                && !at(state, end, TokenKind::Lpar)
                && !at(state, end, TokenKind::Lsqb)
        }
        Memoized::BitwiseOr
        | Memoized::SimpleStmt
        | Memoized::StarExpression
        | Memoized::Expression
        | Memoized::Disjunction
        | Memoized::Strings
        | Memoized::StarTarget
        | Memoized::TargetWithStarAtom
        | Memoized::TPrimary
        | Memoized::DelTarget
        | Memoized::DottedName
        | Memoized::ClosedPattern
        | Memoized::Attr => false,
    }
}

#[expect(
    clippy::inline_always,
    reason = "fold the rule match into a direct call on each memo miss"
)]
#[inline(always)]
fn memo_dispatch(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId> {
    match rule {
        Memoized::SimpleStmt => statement::simple_stmt_raw(source, state, pos, budget),
        Memoized::StarExpression => expression::star_expression_raw(source, state, pos, budget),
        Memoized::Expression => expression::expression_raw(source, state, pos, budget),
        Memoized::Disjunction => expression::disjunction_raw(source, state, pos, budget),
        Memoized::BitwiseOr => expression::bitwise_or_raw(source, state, pos, budget),
        Memoized::Primary => expression::primary_raw(source, state, pos, budget),
        Memoized::Strings => string::strings_raw(source, state, pos, budget),
        Memoized::StarTarget => target::star_target_raw(source, state, pos, budget),
        Memoized::TargetWithStarAtom => {
            target::target_with_star_atom_raw(source, state, pos, budget)
        }
        Memoized::TPrimary => target::t_primary_raw(source, state, pos, budget),
        Memoized::DelTarget => target::del_target_raw(source, state, pos, budget),
        Memoized::DottedName => import::dotted_name_raw(source, state, pos, budget),
        Memoized::ClosedPattern => pattern::closed_pattern_raw(source, state, pos, budget),
        Memoized::Attr => pattern::attr_raw(source, state, pos, budget),
    }
}

fn separator(which: Separated) -> TokenKind {
    match which {
        Separated::CommaStarExpression | Separated::CommaExpression => TokenKind::Comma,
        Separated::OrConjunction => TokenKind::KwOr,
        Separated::AndInversion => TokenKind::KwAnd,
        Separated::SemiSimpleStmt => TokenKind::Semi,
        Separated::CommaSliceOrStarred
        | Separated::CommaArgument
        | Separated::CommaDottedAsName
        | Separated::CommaImportFromAsName
        | Separated::CommaWithItem
        | Separated::CommaTypeParam => TokenKind::Comma,
        Separated::VbarClosedPattern => TokenKind::Vbar,
    }
}

fn separated_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Separated,
) -> Step<NodeId> {
    if !at(state, pos, separator(which)) {
        return no_match();
    }
    let next = pos + 1;
    match which {
        Separated::CommaStarExpression => {
            expression::parse_star_expression(source, state, next, budget)
        }
        Separated::CommaExpression => expression::parse_expression(source, state, next, budget),
        Separated::OrConjunction => expression::parse_conjunction(source, state, next, budget),
        Separated::AndInversion => expression::parse_inversion(source, state, next, budget),
        Separated::SemiSimpleStmt => statement::parse_simple_stmt(source, state, next, budget),
        Separated::CommaSliceOrStarred => expression::slice_or_starred(source, state, next, budget),
        Separated::CommaArgument => argument::argument_item(source, state, next, budget),
        Separated::CommaDottedAsName => import::parse_dotted_as_name(source, state, next, budget),
        Separated::CommaImportFromAsName => {
            import::parse_import_from_as_name(source, state, next, budget)
        }
        Separated::CommaWithItem => compound::parse_with_item(source, state, next, budget),
        Separated::CommaTypeParam => type_param::parse_type_param(source, state, next, budget),
        Separated::VbarClosedPattern => pattern::parse_closed_pattern(source, state, next, budget),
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
    state: &mut Parser,
    budget: usize,
    which: Separated,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = separated_item(source, state, sequence.end, budget, which)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::dispatch::{ExpressionRule1, ExpressionRule2, Rule, TargetRule};
    use super::{
        ExtraRow, MAX_DEPTH, MAX_TOKENS, Memo, MemoRow, MemoSlot, Memoized, end_offset, grow,
        memo_get, memo_put, parse, parse_rule, start_parser,
    };
    use crate::error::ParseError;
    use crate::lexer::tokenize;
    use crate::tree::{
        BoolOperator, CmpOperator, CmpOperatorList, Expr, ExprContext, Literal, LiteralKind, Mod,
        NodeId, NodeKind, NodeList, Operator, Stmt, Tree, UnaryOperator,
    };

    #[test]
    fn file_returns_its_significant_tokens_in_place() {
        let plain = b"\xef\xbb\xbf# heading\nx = (\n f'{item=}'\n)\n";
        let pattern = b"match x:\n    case [first, *rest]: pass\n";
        for (source, patterns) in [(plain.as_slice(), false), (pattern.as_slice(), true)] {
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let kept = super::significant_tokens(&tokens);
            let address = kept.as_ptr();
            let expected = kept.clone();
            let Ok((_, scan, returned)) = super::parse_significant(source, kept) else {
                panic!("parse error");
            };
            assert_eq!(scan, patterns);
            assert_eq!(returned.as_ptr(), address);
            assert_eq!(returned.len(), expected.len());
            for (token, original) in returned.iter().zip(expected) {
                assert!(token.kind == original.kind);
                assert_eq!(token.range.start, original.range.start);
                assert_eq!(token.range.end, original.range.end);
            }
        }
    }

    #[test]
    fn caller_spans_survive_filtering_and_rule_matches() {
        let Ok(mut tokens) = tokenize(b"# ignored\nx") else {
            panic!("lex error");
        };
        let Some(name) = tokens.iter().position(|t| t.kind == super::TokenKind::Name) else {
            panic!("missing name");
        };
        let top = super::action::widen(u32::MAX);
        for (start, end) in [(0, top), (usize::MAX, 1), (2, usize::MAX), (top, top)] {
            tokens[name].range = super::TextRange { start, end };
            let rule = Rule::Expression2(ExpressionRule2::Atom);
            let Ok(Some(hit)) = parse_rule(b"", &tokens, rule) else {
                panic!("expected an atom");
            };
            assert_eq!(hit.end, end);
            let [node] = hit.tree.nodes.as_slice() else {
                panic!("expected one node");
            };
            assert_eq!((node.range.start, node.range.end), (start, end));
            let NodeKind::Expr(Expr::Name { id, .. }) = &node.kind else {
                panic!("expected a name");
            };
            assert_eq!((id.start, id.end), (start, end));
        }
    }

    #[test]
    fn zeroed_memo_rows_preserve_both_end_boundaries() {
        let row = super::empty_row();
        for code in [row.primary, row.saved] {
            assert_eq!(code, 0);
            assert!(matches!(super::decode_direct(0, code), Memo::Unknown));
        }
        let limit = super::action::widen(super::END_LIMIT);
        for end in [0, limit - 1, limit, limit + 1, usize::MAX] {
            let slot = super::encode_memo(Memo::Matched {
                node: NodeId(0),
                end,
            });
            let entry = super::decode_memo(slot);
            if end < limit {
                assert!(matches!(entry, Memo::Matched { node: NodeId(0), end: n } if n == end));
            } else {
                assert!(matches!(entry, Memo::Unknown));
            }
        }
        assert!(matches!(
            super::decode_memo(super::encode_memo(Memo::NoMatch)),
            Memo::NoMatch
        ));
    }

    #[test]
    fn relative_memo_codes_check_the_position_before_adding_or_subtracting() {
        let last = NodeId(super::NODE_LIMIT - 1);
        for pos in [0, 7, MAX_TOKENS] {
            for end in [pos, pos + 1, pos + 1023] {
                let code = super::direct_code(pos, Memo::Matched { node: last, end });
                assert!(code < super::SPILL);
                assert!(matches!(
                    super::decode_direct(pos, code),
                    Memo::Matched { node, end: e } if node.0 == last.0 && e == end
                ));
            }
        }
        for (pos, end) in [(7, 6), (7, 1031), (7, usize::MAX), (usize::MAX, usize::MAX)] {
            let code = super::direct_code(pos, Memo::Matched { node: last, end });
            assert_eq!(code, super::SPILL);
        }
        assert!(matches!(
            super::decode_direct(usize::MAX, u32::MAX),
            Memo::Unknown
        ));
    }

    fn check_promotion(first: Memoized, second: Memoized) {
        let Ok(tokens) = tokenize(b"x") else {
            panic!("lex error");
        };
        let small = Memo::Matched {
            node: NodeId(3),
            end: 1024,
        };
        for (id, end) in [(super::NODE_LIMIT, 1), (0, 1025), (0, 0), (u32::MAX, 1)] {
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            memo_put(&mut state, 1, first, small);
            memo_put(&mut state, 1, second, Memo::NoMatch);
            assert!(state.memo.extra.is_empty());
            let entry = Memo::Matched {
                node: NodeId(id),
                end,
            };
            memo_put(&mut state, 1, second, entry);
            assert_eq!(state.memo.extra.len(), 1);
            assert!(matches!(
                memo_get(&state, 1, second),
                Memo::Matched { node, end: e } if node.0 == id && e == end
            ));
            memo_put(&mut state, 1, second, Memo::NoMatch);
            assert_eq!(state.memo.extra.len(), 1);
            assert!(matches!(memo_get(&state, 1, second), Memo::NoMatch));
            assert!(matches!(
                memo_get(&state, 1, first),
                Memo::Matched {
                    node: NodeId(3),
                    end: 1024
                }
            ));
        }
    }

    #[test]
    fn wide_primary_and_expression_preserve_the_other_entry() {
        check_promotion(Memoized::Primary, Memoized::Expression);
        check_promotion(Memoized::Expression, Memoized::Primary);
    }

    #[test]
    fn share_only_identical_bitwise_or_and_expression_answers() {
        let Ok(tokens) = tokenize(b"x") else {
            panic!("lex error");
        };
        let last = NodeId(1_048_575);
        for (node, end) in [(last, 1021), (NodeId(1), 1021), (last, 1020), (last, 1022)] {
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let pending = Memo::Matched {
                node: last,
                end: 1021,
            };
            assert_eq!(super::direct_code(0, pending), super::TAG - 1);
            memo_put(&mut state, 0, Memoized::BitwiseOr, pending);
            assert!(state.memo.extra.is_empty());
            assert!(matches!(
                memo_get(&state, 0, Memoized::Expression),
                Memo::Unknown
            ));
            memo_put(&mut state, 0, Memoized::Primary, Memo::NoMatch);
            memo_put(
                &mut state,
                0,
                Memoized::Expression,
                Memo::Matched { node, end },
            );
            assert_eq!(state.memo.extra.is_empty(), node.0 == last.0 && end == 1021);
            assert!(matches!(
                memo_get(&state, 0, Memoized::Expression),
                Memo::Matched { node: id, end: e } if id.0 == node.0 && e == end
            ));
            memo_put(&mut state, 0, Memoized::Expression, Memo::NoMatch);
            assert_eq!(state.memo.extra.len(), 1);
            assert!(matches!(
                memo_get(&state, 0, Memoized::Expression),
                Memo::NoMatch
            ));
            assert!(matches!(
                memo_get(&state, 0, Memoized::Primary),
                Memo::NoMatch
            ));
            assert!(matches!(
                memo_get(&state, 0, Memoized::BitwiseOr),
                Memo::Matched {
                    node: NodeId(1_048_575),
                    end: 1021
                }
            ));
        }
    }

    #[test]
    fn overwriting_a_shared_miss_preserves_the_expression() {
        let Ok(tokens) = tokenize(b"x") else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        memo_put(&mut state, 0, Memoized::BitwiseOr, Memo::NoMatch);
        memo_put(&mut state, 0, Memoized::Expression, Memo::NoMatch);
        assert!(state.memo.extra.is_empty());
        memo_put(&mut state, 0, Memoized::BitwiseOr, Memo::Unknown);
        assert_eq!(state.memo.extra.len(), 1);
        assert!(matches!(
            memo_get(&state, 0, Memoized::BitwiseOr),
            Memo::Unknown
        ));
        assert!(matches!(
            memo_get(&state, 0, Memoized::Expression),
            Memo::NoMatch
        ));
    }

    #[test]
    fn memo_rows_use_eight_bytes_and_promote_all_fourteen_slots() {
        assert_eq!(size_of::<MemoSlot>(), 8);
        assert_eq!(size_of::<MemoRow>(), 8);
        assert_eq!(size_of::<ExtraRow>(), 14 * size_of::<MemoSlot>());
        let Ok(tokens) = tokenize(b"a + b") else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        assert!(matches!(
            memo_get(&state, 0, Memoized::SimpleStmt),
            Memo::Unknown
        ));
        memo_put(&mut state, 0, Memoized::SimpleStmt, Memo::NoMatch);
        for end in [0, 1, 255, 256, 65_536, 16_777_216, MAX_TOKENS] {
            memo_put(
                &mut state,
                0,
                Memoized::Attr,
                Memo::Matched {
                    node: NodeId(u32::MAX),
                    end,
                },
            );
            let entry = memo_get(&state, 0, Memoized::Attr);
            assert!(matches!(entry, Memo::Matched { node: NodeId(u32::MAX), end: n } if n == end));
            assert!(matches!(
                memo_get(&state, 0, Memoized::SimpleStmt),
                Memo::NoMatch
            ));
            assert!(matches!(
                memo_get(&state, 0, Memoized::Primary),
                Memo::Unknown
            ));
        }
        assert_eq!(state.memo.extra.len(), 1);
    }

    #[test]
    fn extra_rows_are_allocated_once_per_position_on_first_write() {
        let Ok(tokens) = tokenize(b"a + b") else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        let len = state.memo.rows.len();
        memo_put(&mut state, len, Memoized::Strings, Memo::NoMatch);
        assert!(matches!(
            memo_get(&state, len, Memoized::Strings),
            Memo::Unknown
        ));
        for i in 0..len {
            memo_put(&mut state, i, Memoized::Primary, Memo::NoMatch);
            memo_put(
                &mut state,
                i,
                Memoized::Expression,
                Memo::Matched {
                    node: NodeId(1),
                    end: i,
                },
            );
            assert!(matches!(
                memo_get(&state, i, Memoized::BitwiseOr),
                Memo::Unknown
            ));
        }
        assert!(state.memo.extra.is_empty());
        for i in (0..len).rev() {
            memo_put(&mut state, i, Memoized::Disjunction, Memo::NoMatch);
            memo_put(
                &mut state,
                i,
                Memoized::Attr,
                Memo::Matched {
                    node: NodeId(2),
                    end: i,
                },
            );
            assert_eq!(state.memo.extra.len(), len - i);
        }
        for i in 0..len {
            assert!(matches!(
                memo_get(&state, i, Memoized::Primary),
                Memo::NoMatch
            ));
            assert!(
                matches!(memo_get(&state, i, Memoized::Expression), Memo::Matched {node:NodeId(1),end} if end==i)
            );
            assert!(matches!(
                memo_get(&state, i, Memoized::Disjunction),
                Memo::NoMatch
            ));
            assert!(matches!(
                memo_get(&state, i, Memoized::BitwiseOr),
                Memo::Unknown
            ));
            assert!(
                matches!(memo_get(&state, i, Memoized::Attr), Memo::Matched {node:NodeId(2),end} if end==i)
            );
        }
    }

    fn dump(source: &str) -> String {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return String::from("lex error");
        };
        match parse(source.as_bytes(), &tokens) {
            Ok(parsed) => render(source, &parsed, parsed.root),
            Err(ParseError::InvalidSyntax { .. }) => String::from("invalid syntax"),
            Err(ParseError::TooDeep { .. }) => String::from("too deep"),
            Err(ParseError::TooLarge) => String::from("too large"),
        }
    }

    fn span(start: u32, len: u32) -> core::ops::Range<usize> {
        let start = usize::try_from(start).unwrap();
        start..start + usize::try_from(len).unwrap()
    }

    fn list(source: &str, parsed: &Tree, ids: NodeList) -> String {
        let items: Vec<String> = parsed.lists[span(ids.start, ids.len)]
            .iter()
            .map(|id| render(source, parsed, *id))
            .collect();
        format!("[{}]", items.join(", "))
    }

    fn context(ctx: ExprContext) -> &'static str {
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
            ExprContext::Del => "Del",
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

    fn constant(source: &str, value: Literal) -> String {
        match value.kind {
            LiteralKind::True => String::from("True"),
            LiteralKind::False => String::from("False"),
            LiteralKind::None => String::from("None"),
            LiteralKind::Ellipsis => String::from("Ellipsis"),
            LiteralKind::Int | LiteralKind::Float | LiteralKind::Complex => {
                String::from(&source[value.range.start..value.range.end])
            }
            LiteralKind::Str | LiteralKind::Bytes => String::from("string"),
        }
    }

    fn number_kind(source: &str) -> &'static str {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return "lex error";
        };
        let Ok(parsed) = parse(source.as_bytes(), &tokens) else {
            return "parse error";
        };
        let found = parsed.nodes.iter().find_map(|node| {
            if let NodeKind::Expr(Expr::Constant { value, .. }) = &node.kind {
                Some(value.kind)
            } else {
                None
            }
        });
        match found {
            Some(LiteralKind::Int) => "int",
            Some(LiteralKind::Float) => "float",
            Some(LiteralKind::Complex) => "complex",
            Some(
                LiteralKind::Str
                | LiteralKind::Bytes
                | LiteralKind::True
                | LiteralKind::False
                | LiteralKind::None
                | LiteralKind::Ellipsis,
            )
            | None => "none",
        }
    }

    fn comparisons(parsed: &Tree, ops: CmpOperatorList) -> String {
        let ops: Vec<&str> = parsed.cmp_operators[span(ops.start, ops.len)]
            .iter()
            .map(|op| comparison(*op))
            .collect();
        ops.join(", ")
    }

    fn statement(source: &str, parsed: &Tree, stmt: &Stmt) -> String {
        match stmt {
            Stmt::Expr { value } => format!("Expr({})", render(source, parsed, *value)),
            Stmt::Pass => String::from("Pass"),
            Stmt::Raise { exc, cause } => {
                let shown: Vec<String> = [exc, cause]
                    .iter()
                    .filter_map(|part| part.map(|id| render(source, parsed, id)))
                    .collect();
                if shown.is_empty() {
                    String::from("Raise")
                } else {
                    format!("Raise({})", shown.join(", "))
                }
            }
            Stmt::FunctionDef { .. }
            | Stmt::AsyncFunctionDef { .. }
            | Stmt::ClassDef { .. }
            | Stmt::Return { .. }
            | Stmt::Delete { .. }
            | Stmt::Assign { .. }
            | Stmt::TypeAlias { .. }
            | Stmt::AugAssign { .. }
            | Stmt::AnnAssign { .. }
            | Stmt::For { .. }
            | Stmt::AsyncFor { .. }
            | Stmt::While { .. }
            | Stmt::If { .. }
            | Stmt::With { .. }
            | Stmt::AsyncWith { .. }
            | Stmt::Match { .. }
            | Stmt::Try { .. }
            | Stmt::TryStar { .. }
            | Stmt::Assert { .. }
            | Stmt::Import { .. }
            | Stmt::ImportFrom { .. }
            | Stmt::Global { .. }
            | Stmt::Nonlocal { .. }
            | Stmt::Break
            | Stmt::Continue => String::from("unexpected statement"),
        }
    }

    fn expression(source: &str, parsed: &Tree, expr: &Expr, start: usize, end: usize) -> String {
        match expr {
            Expr::BoolOp { op, values } => {
                let op = match op {
                    BoolOperator::And => "And",
                    BoolOperator::Or => "Or",
                };
                format!("BoolOp({op}, {})", list(source, parsed, *values))
            }
            Expr::NamedExpr { target, value } => format!(
                "NamedExpr({}, {})",
                render(source, parsed, *target),
                render(source, parsed, *value)
            ),
            Expr::BinOp { left, op, right } => format!(
                "BinOp({}, {}, {})",
                render(source, parsed, *left),
                operator(*op),
                render(source, parsed, *right)
            ),
            Expr::UnaryOp { op, operand } => {
                format!(
                    "UnaryOp({}, {})",
                    unary(*op),
                    render(source, parsed, *operand)
                )
            }
            Expr::IfExp { test, body, orelse } => format!(
                "IfExp({}, {}, {})",
                render(source, parsed, *test),
                render(source, parsed, *body),
                render(source, parsed, *orelse)
            ),
            Expr::Await { value } => format!("Await({})", render(source, parsed, *value)),
            Expr::Compare {
                left,
                ops,
                comparators,
            } => format!(
                "Compare({}, [{}], {})",
                render(source, parsed, *left),
                comparisons(parsed, *ops),
                list(source, parsed, *comparators)
            ),
            Expr::Call {
                func,
                args,
                keywords,
            } => format!(
                "Call({}, {}, {})",
                render(source, parsed, *func),
                list(source, parsed, *args),
                list(source, parsed, *keywords)
            ),
            Expr::Constant { value, .. } => format!("Constant({})", constant(source, *value)),
            Expr::Attribute { value, attr, ctx } => format!(
                "Attribute({}, {}, {})",
                render(source, parsed, *value),
                &source[attr.start..attr.end],
                context(*ctx)
            ),
            Expr::Subscript { value, slice, ctx } => format!(
                "Subscript({}, {}, {})",
                render(source, parsed, *value),
                render(source, parsed, *slice),
                context(*ctx)
            ),
            Expr::Starred { value, ctx } => format!(
                "Starred({}, {})",
                render(source, parsed, *value),
                context(*ctx)
            ),
            Expr::Name { id, ctx } => {
                assert_eq!((id.start, id.end), (start, end));
                format!("Name({}, {})", &source[id.start..id.end], context(*ctx))
            }
            Expr::Tuple { elts, ctx } => {
                format!("Tuple({}, {})", list(source, parsed, *elts), context(*ctx))
            }
            Expr::Lambda { .. }
            | Expr::Dict { .. }
            | Expr::Set { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::List { .. }
            | Expr::Slice { .. } => String::from("unexpected expression"),
        }
    }

    fn render(source: &str, parsed: &Tree, id: NodeId) -> String {
        let node = &parsed.nodes[usize::try_from(id.0).unwrap()];
        let (start, end) = (node.range.start, node.range.end);
        let shown = match &node.kind {
            NodeKind::Mod(Mod::Module { body, .. }) => {
                return format!("Module({})", list(source, parsed, *body));
            }
            NodeKind::Stmt(stmt) => statement(source, parsed, stmt),
            NodeKind::Expr(expr) => expression(source, parsed, expr, start, end),
            NodeKind::Mod(
                Mod::Interactive { .. } | Mod::Expression { .. } | Mod::FunctionType { .. },
            )
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::Alias(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..) => String::from("unexpected node"),
        };
        format!("{shown}@{start}..{end}")
    }

    const ACCEPTED: usize = 60;

    fn nested(depth: usize) -> String {
        format!("{}x{}\n", "(".repeat(depth), ")".repeat(depth))
    }

    fn outcome(source: &str) -> &'static str {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return "lex error";
        };
        match parse(source.as_bytes(), &tokens) {
            Ok(_) => "ok",
            Err(ParseError::InvalidSyntax { .. }) => "invalid syntax",
            Err(ParseError::TooDeep { .. }) => "too deep",
            Err(ParseError::TooLarge) => "too large",
        }
    }

    fn nested_calls(opening: &str, depth: usize) -> String {
        format!("{}x{}\n", opening.repeat(depth), ")".repeat(depth))
    }

    fn enclosed(opening: &str, closing: &str, depth: usize) -> String {
        format!("{}x{}\n", opening.repeat(depth), closing.repeat(depth))
    }

    fn wrapped(parts: [&str; 5], depth: usize) -> String {
        let [pre, open, mid, close, post] = parts;
        format!(
            "{pre}{}{mid}{}{post}\n",
            open.repeat(depth),
            close.repeat(depth)
        )
    }

    fn comparison_chain(operator: &str, depth: usize) -> String {
        format!(
            "{}x{}\n",
            format!("x {operator} (").repeat(depth),
            ")".repeat(depth)
        )
    }

    fn prefixed(prefix: &str, count: usize) -> String {
        format!("{}x\n", prefix.repeat(count))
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
    fn single_atoms_keep_the_expression_depth_limit() {
        for (text, pos) in [
            ("name,", 0),
            ("42", 0),
            ("True:", 0),
            ("(False)", 1),
            ("[None]", 1),
            ("{x}", 1),
            ("x;", 0),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let run = |budget| {
                let mut state = start_parser(&tokens)?;
                super::expression::expression_raw(source, &mut state, pos, budget)
            };
            assert!(matches!(run(15), Err(ParseError::TooDeep { .. })), "{text}");
            assert!(
                matches!(run(16), Ok(Some(hit)) if hit.end == pos + 1),
                "{text}"
            );
        }
    }

    #[test]
    fn primary_expressions_continue_past_operators() {
        for text in [
            "f(x).items[0]",
            "f(x).items[0] ** 2 + 1",
            "a.b() == c and not d",
            "a[0] if ready else g()",
            "await f(x)",
            "-a.b() ** 2",
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let found = super::expression::parse_expression(source, &mut state, 0, MAX_DEPTH);
            assert!(
                matches!(found, Ok(Some(hit)) if hit.end + 2 == state.tokens.len()),
                "{text}"
            );
        }
    }

    #[test]
    fn keyword_arguments_skip_speculative_expressions() {
        let source = b"f(flag=True)";
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        for budget in [32, 33, MAX_DEPTH] {
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            assert!(matches!(
                super::expression::parse_genexp(source, &mut state, 1, budget + 1),
                Ok(None)
            ));
            assert!(matches!(
                super::argument::argument_item(source, &mut state, 2, budget),
                Ok(None)
            ));
            let entry = memo_get(&state, 2, Memoized::Expression);
            assert_eq!(matches!(entry, Memo::Unknown), budget > 32);
        }
        for text in [
            "f(flag=True)",
            "f(x, k=x, **kwargs)",
            "f(x := 1)",
            "f(x == y)",
            "f(x for x in y)",
            "f(x=1, *args, y=2)",
        ] {
            assert_eq!(outcome(text), "ok", "{text}");
        }
        for text in ["f(x=)", "f(x=1, y)", "f(x=1 for x in y)"] {
            assert_eq!(outcome(text), "invalid syntax", "{text}");
        }
    }

    #[test]
    fn short_expression_statement_skips_temporary_targets() {
        for text in [
            "f(x).items[0]\nvalue = 1",
            "f(x).a.b.c.d.e.f.g.h.i.j.k.l.m.n",
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let found = super::statement::parse_assignment(source, &mut state, 0, MAX_DEPTH);
            assert!(matches!(found, Ok(None)));
            assert!(state.arena.nodes.is_empty(), "{text}");
        }
    }

    #[test]
    fn colons_on_the_right_do_not_start_a_chained_target() {
        for text in [
            "x = a[1:]",
            "x = {k: v}",
            "x = lambda y: y",
            "x = f'{y:02}'",
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let found = super::statement::parse_assignment(source, &mut state, 0, MAX_DEPTH);
            assert!(
                matches!(found, Ok(Some(hit)) if hit.end + 2 == state.tokens.len()),
                "{text}"
            );
            assert!(
                matches!(memo_get(&state, 2, Memoized::StarTarget), Memo::Unknown),
                "{text}"
            );
        }
    }

    fn check_bare_target(text: &str, budget: usize, cached: bool) {
        let source = text.as_bytes();
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        let sub =
            super::target::parse_single_subscript_attribute_target(source, &mut state, 0, budget);
        assert!(matches!(sub, Ok(None)));
        let star = super::target::parse_star_target(source, &mut state, 0, budget);
        assert!(matches!(star, Ok(Some(hit)) if hit.end == 1));
        assert_eq!(!state.memo.extra.is_empty(), cached, "{text}");
    }

    #[test]
    fn bare_targets_skip_trailer_probes_only_with_budget_to_spare() {
        for text in ["x = y", "x, y", "x in items", "x += 1"] {
            check_bare_target(text, 33, true);
            check_bare_target(text, 34, false);
        }
        for text in ["x.y = z", "x[i] = z", "x().y = z", "x().y, z = pair"] {
            assert_eq!(outcome(text), "ok", "{text}");
        }
    }

    #[test]
    fn assignment_scan_preserves_targets_and_chains() {
        for text in [
            "a = b = f(x).items[0]",
            "a = b[1:] = c = {k: v}",
            "a = f(key=x)",
            "a = b[:] = lambda x: x",
            "a.b: int = 0",
            "a.b **= 2",
            "a[\n    i\n] += x",
            "a.b.c.d.e.f.g.h.i = 1",
            "x = a.b.c.d.e.f.g.h.i = 1",
            "f(x).a.b.c.d.e.f.g.h.i.j.k.l.m.n += 1",
            "a.b.c.d.e.f.g.h.i.j.k.l.m.n.o.p.q = 1",
            "x = f(x).a.b.c.d.e.f.g.h.i.j.k.l.m.n = 1",
        ] {
            assert_eq!(outcome(text), "ok", "{text}");
        }
    }

    #[test]
    fn closing_delimiters_preserve_depth_errors() {
        for text in ["()", "[]", "{}"] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            if text == "()" {
                assert!(matches!(
                    super::expression::parse_arguments(source, &mut state, 1, 1),
                    Err(ParseError::TooDeep { offset: 1 })
                ));
                assert!(matches!(
                    super::expression::parse_arguments(source, &mut state, 1, 33),
                    Ok(None)
                ));
            }
            assert!(matches!(
                super::expression::expression_raw(source, &mut state, 1, 1),
                Err(ParseError::TooDeep { offset: 1 })
            ));
            assert!(matches!(
                super::expression::expression_raw(source, &mut state, 1, 33),
                Ok(None)
            ));
        }
    }

    #[test]
    fn call_arguments_keep_generators_and_trailing_commas() {
        for text in [
            "f()",
            "f(g(x + 1))",
            "f(x := g())",
            "f((x := g()))",
            "f(x=1)",
            "f(*args)",
            "f(x,)",
            "f(g(), h(k()))",
            "f(x for x in items)",
            "f(x=1, *a, **b,)",
        ] {
            assert_eq!(outcome(text), "ok", "{text}");
        }
        for text in [
            "f(,)",
            "f(x,,)",
            "f(x for x in items,)",
            "f(x=1, y)",
            "f(x :=)",
            "f(x y)",
        ] {
            assert_eq!(outcome(text), "invalid syntax", "{text}");
        }
    }

    #[test]
    fn single_string_keeps_adjacent_parts_and_depth_checks() {
        for (text, end, single) in [
            ("'a'", 1, true),
            ("b'a' b'b'", 2, false),
            ("'a' f'b'", 4, false),
            ("'a' t'b'", 1, true),
            ("f'a'", 3, false),
            ("t'a'", 3, false),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let run = |budget| {
                let mut state = start_parser(&tokens)?;
                let hit = super::string::parse_strings(source, &mut state, 0, budget)?;
                let entry = memo_get(&state, 0, Memoized::Strings);
                assert_eq!(
                    matches!(entry, Memo::Unknown),
                    single && budget > 33,
                    "{text} with budget {budget}"
                );
                Ok(hit)
            };
            assert!(matches!(run(1), Err(ParseError::TooDeep { offset: 0 })));
            for budget in [33, 34, MAX_DEPTH] {
                assert!(
                    matches!(run(budget), Ok(Some(hit)) if hit.end == end),
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn single_and_grouped_statements_keep_source_order() {
        assert_eq!(
            dump("pass\npass; pass;\npass"),
            "Module([Pass@0..4, Pass@5..9, Pass@11..15, Pass@17..21])"
        );
        for text in ["pass;;", "pass; pass +", "pass pass", ";pass"] {
            assert_eq!(outcome(text), "invalid syntax", "{text}");
        }
    }

    #[test]
    fn simple_statements_only_use_the_cache_near_the_depth_limit() {
        let source = b"pass; pass;";
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        for budget in [34, 35, MAX_DEPTH] {
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let Ok(Some(hit)) = super::statement::parse_simple_stmts(source, &mut state, 0, budget)
            else {
                panic!("failed with budget {budget}");
            };
            assert_eq!(hit.value.len(), 2);
            assert_eq!(state.arena.nodes.len(), 2);
            for pos in [0, 2] {
                let entry = memo_get(&state, pos, Memoized::SimpleStmt);
                assert_eq!(matches!(entry, Memo::Matched { .. }), budget == 34);
            }
        }
    }

    #[test]
    fn statements_stop_before_dedent_and_eof() {
        let source = b"if x:\n    pass\n";
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        let Ok(Some(hit)) = super::statement::parse_statements(source, &mut state, 0, MAX_DEPTH)
        else {
            panic!("expected a block");
        };
        assert_eq!(hit.end, state.tokens.len() - 1);
        for pos in [hit.end - 1, hit.end] {
            assert!(matches!(
                memo_get(&state, pos, Memoized::SimpleStmt),
                Memo::Unknown
            ));
            assert!(matches!(
                super::statement::parse_statements(source, &mut state, pos, 1),
                Err(ParseError::TooDeep { .. })
            ));
        }
    }

    #[test]
    fn keyword_statement_keeps_the_depth_check_on_earlier_alternatives() {
        let source = b"pass";
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        let run = |budget| {
            let mut state = start_parser(&tokens)?;
            super::statement::simple_stmt_raw(source, &mut state, 0, budget)
        };
        assert!(matches!(run(18), Err(ParseError::TooDeep { offset: 0 })));
        assert!(matches!(run(19), Ok(Some(hit)) if hit.end == 1));
        assert!(matches!(run(33), Ok(Some(hit)) if hit.end == 1));
    }

    #[test]
    fn star_expression_caches_stars_and_preserves_low_budget_entries() {
        for (text, budget, cached) in [("x", 34, false), ("x", 33, true), ("*x", 34, true)] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let found = super::expression::parse_star_expression(source, &mut state, 0, budget);
            assert!(matches!(found, Ok(Some(_))));
            let entry = memo_get(&state, 0, Memoized::StarExpression);
            assert_eq!(matches!(entry, Memo::Matched { .. }), cached);
            if !cached {
                assert!(matches!(entry, Memo::Unknown));
                assert!(matches!(
                    memo_get(&state, 0, Memoized::Expression),
                    Memo::Matched { .. }
                ));
            }
        }
    }

    #[test]
    fn starred_tuple_reuses_the_bitwise_expression_at_the_depth_limit() {
        let tuple = |count| format!("(*{}z,)", "-".repeat(count));
        assert_eq!(outcome(&tuple(589)), "ok");
        assert_eq!(outcome(&tuple(590)), "too deep");
    }

    fn check_binary_prefix(rule: ExpressionRule2, text: &str) {
        let source = text.as_bytes();
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        let Ok(mut state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        let Ok(Some(hit)) = rule.parse(source, &mut state, 0, MAX_DEPTH) else {
            panic!("failed to parse {text}");
        };
        assert_eq!(hit.end, 5, "{text}");
        if let ExpressionRule2::BitwiseOr = rule {
            let super::RuleValue::Node(id) = hit.value else {
                panic!("expected expression node");
            };
            let cached = memo_get(&state, 0, Memoized::BitwiseOr);
            assert!(matches!(cached, Memo::Matched { node, end: 5 } if node.0 == id.0));
        }
    }

    #[test]
    fn binary_rules_keep_the_longest_complete_prefix() {
        for (rule, operator) in [
            (ExpressionRule2::BitwiseOr, "|"),
            (ExpressionRule2::BitwiseXor, "^"),
            (ExpressionRule2::BitwiseAnd, "&"),
            (ExpressionRule2::ShiftExpr, "<<"),
            (ExpressionRule2::ShiftExpr, ">>"),
            (ExpressionRule2::Sum, "+"),
            (ExpressionRule2::Sum, "-"),
            (ExpressionRule2::Term, "*"),
            (ExpressionRule2::Term, "/"),
            (ExpressionRule2::Term, "//"),
            (ExpressionRule2::Term, "%"),
            (ExpressionRule2::Term, "@"),
        ] {
            check_binary_prefix(rule, &format!("a {operator} b {operator} c ,"));
            check_binary_prefix(rule, &format!("a {operator} b {operator} c {operator}"));
        }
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
    fn comparisons_keep_complete_pairs_and_spans() {
        let single = "Compare(Name(x, Load)@0..1, [IsNot], [Name(y, Load)@9..10])@0..10";
        let chain = "Compare(Name(x, Load)@0..1, [IsNot, NotIn], [Name(y, Load)@9..10, Name(z, Load)@18..19])@0..19";
        for (text, end, expected) in [
            ("x is not y", 10, single),
            ("x is not y not in z", 19, chain),
            ("x is not y not in", 10, single),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let rule = Rule::Expression1(ExpressionRule1::Comparison);
            let Ok(Some(hit)) = parse_rule(source, &tokens, rule) else {
                panic!("failed to parse {text}");
            };
            let super::RuleValue::Node(id) = hit.value else {
                panic!("expected comparison node");
            };
            assert_eq!(hit.end, end, "{text}");
            assert_eq!(render(text, &hit.tree, id), expected, "{text}");
        }
        assert_eq!(refused_at("pass\nx is not y not in\nz +\n"), Some(5));
    }

    #[test]
    fn incomplete_operators_keep_the_first_operand() {
        let cases = [
            (Rule::Expression1(ExpressionRule1::Expression), "x if", 1),
            (
                Rule::Expression1(ExpressionRule1::Expression),
                "x or y if z",
                6,
            ),
            (
                Rule::Expression1(ExpressionRule1::Expression),
                "x if y else",
                1,
            ),
            (Rule::Expression1(ExpressionRule1::Comparison), "x | y <", 5),
            (
                Rule::Expression1(ExpressionRule1::Comparison),
                "x is not",
                1,
            ),
            (
                Rule::Expression1(ExpressionRule1::Comparison),
                "x not in",
                1,
            ),
            (
                Rule::Expression1(ExpressionRule1::Comparison),
                "x < y <=",
                5,
            ),
            (Rule::Expression2(ExpressionRule2::Power), "x **", 1),
            (Rule::Expression2(ExpressionRule2::Power), "await f() **", 9),
            (Rule::Expression2(ExpressionRule2::Factor), "-x **", 2),
            (
                Rule::Expression1(ExpressionRule1::Conjunction),
                "not x and",
                5,
            ),
            (Rule::Expression1(ExpressionRule1::Disjunction), "x or", 1),
            (
                Rule::Expression1(ExpressionRule1::Disjunction),
                "x and y or",
                7,
            ),
        ];
        for (rule, text, end) in cases {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(Some(hit)) = parse_rule(source, &tokens, rule) else {
                panic!("missing operand in {text}");
            };
            assert_eq!(hit.end, end, "{text}");
            assert!(parse(source, &tokens).is_err(), "{text}");
        }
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
    fn primary_growth_stops_without_rebuilding_the_atom() {
        let long = format!("x{}", ".y".repeat(513));
        for (text, end, nodes) in [
            ("x,", 1, 1),
            ("x.y + z", 3, 2),
            ("x.y().z", 7, 4),
            (long.as_str(), 1027, 514),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let Ok(Some(hit)) = grow(source, &mut state, 0, MAX_DEPTH, Memoized::Primary) else {
                panic!("failed to grow {text}");
            };
            assert_eq!(hit.end, end, "{text}");
            assert_eq!(state.arena.nodes.len(), nodes, "{text}");
            assert_eq!(state.memo.rows[0].primary == super::SPILL, end >= 1024);
            let cached = memo_get(&state, 0, Memoized::Primary);
            assert!(
                matches!(cached, Memo::Matched { node, end: q } if node.0 == hit.value.0 && q == end)
            );
        }
    }

    #[test]
    fn attribute_chain_is_left_recursive() {
        assert_eq!(
            dump("a.b.c"),
            "Module([Expr(Attribute(Attribute(Name(a, Load)@0..1, b, Load)@0..3, c, Load)@0..5)@0..5])"
        );
    }

    #[test]
    fn nested_single_arguments_keep_their_nodes_and_spans() {
        assert_eq!(
            dump("f(g(x))"),
            "Module([Expr(Call(Name(f, Load)@0..1, [Call(Name(g, Load)@2..3, [Name(x, Load)@4..5], [])@2..6], [])@0..7)@0..7])"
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
    fn star_expressions_build_the_first_starred_node_once() {
        for (text, end, nodes, expected) in [
            ("*xs", 2, 2, "Starred(Name(xs, Load)@1..3, Load)@0..3"),
            (
                "*xs,",
                3,
                3,
                "Tuple([Starred(Name(xs, Load)@1..3, Load)@0..3], Load)@0..4",
            ),
            (
                "*xs, y,",
                5,
                4,
                "Tuple([Starred(Name(xs, Load)@1..3, Load)@0..3, Name(y, Load)@5..6], Load)@0..7",
            ),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok(mut state) = start_parser(&tokens) else {
                panic!("invalid tokens");
            };
            let Ok(Some(hit)) =
                super::expression::parse_star_expressions(source, &mut state, 0, MAX_DEPTH)
            else {
                panic!("failed to parse {text}");
            };
            assert_eq!(hit.end, end, "{text}");
            assert_eq!(state.arena.nodes.len(), nodes, "{text}");
            assert_eq!(render(text, &state.arena, hit.value), expected, "{text}");
        }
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
    fn number_kinds() {
        let cases = [
            ("1", "int"),
            ("0x1e", "int"),
            ("0o17", "int"),
            ("0b10", "int"),
            ("1_000", "int"),
            ("1.5", "float"),
            ("1.", "float"),
            (".5", "float"),
            ("1e5", "float"),
            ("1E-5", "float"),
            ("1j", "complex"),
            ("1.5J", "complex"),
            ("1e5j", "complex"),
            ("0.5", "float"),
            ("0e0", "float"),
            ("0_0", "int"),
            ("x if 09else y", "float"),
            ("x if 0_1else y", "float"),
            ("x if 00else y", "int"),
            ("x if 0_0else y", "int"),
            ("x if 9else y", "int"),
            ("1_0j", "complex"),
            ("0j", "complex"),
        ];
        for (source, kind) in cases {
            assert_eq!(number_kind(source), kind, "{source}");
        }
    }

    fn truncated(source: &str, keep: usize) -> &'static str {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return "lex error";
        };
        match parse(source.as_bytes(), &tokens[..keep]) {
            Ok(_) => "ok",
            Err(ParseError::InvalidSyntax { .. }) => "invalid syntax",
            Err(ParseError::TooDeep { .. }) => "too deep",
            Err(ParseError::TooLarge) => "too large",
        }
    }

    #[test]
    fn empty_token_list_is_refused() {
        assert!(matches!(
            parse(b"", &[]),
            Err(ParseError::InvalidSyntax { offset: 0 })
        ));
    }

    #[test]
    fn token_list_without_end_of_file_is_refused() {
        assert_eq!(truncated("x\n", 2), "invalid syntax");
    }

    #[test]
    fn token_list_ending_in_an_open_parenthesis_is_refused() {
        assert_eq!(truncated("(x)\n", 1), "invalid syntax");
    }

    fn refused_at(source: &str) -> Option<usize> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        match parse(source.as_bytes(), &tokens) {
            Err(ParseError::InvalidSyntax { offset }) => Some(offset),
            Ok(_) | Err(ParseError::TooDeep { .. } | ParseError::TooLarge) => None,
        }
    }

    #[test]
    fn refusal_names_the_start_of_the_statement_that_failed() {
        assert_eq!(refused_at("a +\n"), Some(0));
        assert_eq!(refused_at("pass\nx := 1\n"), Some(5));
        assert_eq!(refused_at("pass\npass\na;;b\n"), Some(10));
    }

    #[test]
    fn refusal_names_an_unexpected_indent() {
        assert_eq!(refused_at("pass\n  pass\n"), Some(5));
    }

    #[test]
    fn refusal_of_a_statement_followed_by_junk_names_that_statement() {
        assert_eq!(refused_at("a b\n"), Some(0));
    }

    #[test]
    fn refusal_of_an_unusable_token_list_names_offset_zero() {
        assert_eq!(truncated_offset("x\n", 2), Some(0));
    }

    fn truncated_offset(source: &str, keep: usize) -> Option<usize> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        match parse(source.as_bytes(), &tokens[..keep]) {
            Err(ParseError::InvalidSyntax { offset }) => Some(offset),
            Ok(_) | Err(ParseError::TooDeep { .. } | ParseError::TooLarge) => None,
        }
    }

    #[test]
    fn bare_raise() {
        assert_eq!(dump("raise\n"), "Module([Raise@0..5])");
    }

    #[test]
    fn bare_raise_before_another_statement() {
        assert_eq!(dump("raise; pass\n"), "Module([Raise@0..5, Pass@7..11])");
    }

    #[test]
    fn raise_with_a_cause() {
        assert_eq!(
            dump("raise a from b\n"),
            "Module([Raise(Name(a, Load)@6..7, Name(b, Load)@13..14)@0..14])"
        );
    }

    #[test]
    fn raise_with_a_dangling_from_is_refused() {
        assert_eq!(dump("raise a from\n"), "invalid syntax");
    }

    #[test]
    fn empty_statement_between_semicolons_is_refused() {
        assert_eq!(dump("a;;b\n"), "invalid syntax");
    }

    #[test]
    fn assignment_expression_as_a_statement_is_refused() {
        assert_eq!(dump("x := 1\n"), "invalid syntax");
    }

    #[test]
    fn chained_assignment_expression_is_refused() {
        assert_eq!(dump("(a := 1 := 2)\n"), "invalid syntax");
    }

    #[test]
    fn trailing_semicolon_takes_the_gathered_alternative() {
        assert_eq!(dump("pass;\n"), "Module([Pass@0..4])");
    }

    #[test]
    fn moderate_nesting_is_accepted() {
        assert_eq!(
            dump(&nested(ACCEPTED)),
            format!(
                "Module([Expr(Name(x, Load)@{ACCEPTED}..{})@0..{}])",
                ACCEPTED + 1,
                2 * ACCEPTED + 1
            )
        );
    }

    #[test]
    fn nested_expressions_at_cpython_probe_depths() {
        assert_eq!(
            dump(&wrapped(["", "(", "0", ")", ""], 48)),
            "Module([Expr(Constant(0)@48..49)@0..97])"
        );
        let cases: [(&str, &str, &[usize]); 5] = [
            ("(", ")", &[44, 45, 46, 48]),
            ("[", "]", &[38, 39, 40, 44, 45, 46, 48]),
            ("a(", ")", &[48]),
            ("(x<", ")", &[37, 38, 39, 40, 44, 45, 46, 48]),
            ("f\"{", "}\"", &[35, 37, 38, 39, 40, 44, 45, 46, 48]),
        ];
        for (opening, closing, depths) in cases {
            for depth in depths {
                let text = wrapped(["", opening, "0", closing, ""], *depth);
                assert_eq!(outcome(&text), "ok", "{text}");
            }
        }
    }

    #[test]
    fn nesting_past_the_depth_limit_is_refused() {
        assert_eq!(outcome(&nested(ACCEPTED + 1)), "too deep");
    }

    #[test]
    fn deepest_accepted_prefix_chains_fit_a_default_thread() {
        assert_eq!(outcome(&prefixed("-", 588)), "ok");
        assert_eq!(outcome(&prefixed("not ", 588)), "ok");
        assert_eq!(outcome(&prefixed("x if x else ", 588)), "ok");
        assert_eq!(outcome(&prefixed("x ** ", 588)), "ok");
        assert_eq!(outcome(&prefixed("-", 589)), "too deep");
        assert_eq!(outcome(&nested_calls("f(", 70)), "ok");
        assert_eq!(outcome(&nested_calls("f(", 71)), "too deep");
        assert_eq!(outcome(&nested_calls("f(*", 62)), "ok");
        assert_eq!(outcome(&nested_calls("f(*", 63)), "too deep");
        assert_eq!(outcome(&nested_calls("f(a=", 59)), "ok");
        assert_eq!(outcome(&nested_calls("f(a=", 60)), "too deep");
        assert_eq!(outcome(&nested_calls("f(**", 59)), "ok");
        assert_eq!(outcome(&nested_calls("f(**", 60)), "too deep");
        assert_eq!(outcome(&enclosed("[", "]", 56)), "ok");
        assert_eq!(outcome(&enclosed("[", "]", 57)), "too deep");
        assert_eq!(outcome(&enclosed("{1: ", "}", 56)), "ok");
        assert_eq!(outcome(&enclosed("{1: ", "}", 57)), "too deep");
        assert_eq!(outcome(&enclosed("{**", "}", 85)), "ok");
        assert_eq!(outcome(&enclosed("{**", "}", 86)), "too deep");
        assert_eq!(outcome(&prefixed("lambda: ", 588)), "ok");
        assert_eq!(outcome(&prefixed("lambda: ", 589)), "too deep");
        for (opening, closing, accepted) in [
            ("lambda x=", ": x", 168),
            ("lambda *, x=", ": x", 168),
            ("lambda a, /, x=", ": x", 196),
            ("(lambda: ", ")", 54),
            ("f(a=lambda: ", ")", 54),
            ("f(lambda: ", ")", 62),
        ] {
            assert_eq!(outcome(&enclosed(opening, closing, accepted)), "ok");
            assert_eq!(
                outcome(&enclosed(opening, closing, accepted + 1)),
                "too deep"
            );
        }
        for operator in ["<", "not in", "is not"] {
            assert_eq!(outcome(&comparison_chain(operator, 53)), "ok");
            assert_eq!(outcome(&comparison_chain(operator, 54)), "too deep");
        }
    }

    fn elif_chain(count: usize, tail: &str) -> String {
        format!("if x:\n pass\n{}{tail}", "elif x:\n pass\n".repeat(count))
    }

    fn nested_blocks(keyword: &str, depth: usize, body: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            source = format!("{source}{}{keyword} x:\n", " ".repeat(level));
        }
        source = format!("{source}{}{body}\n", " ".repeat(depth));
        source
    }

    #[test]
    fn deepest_accepted_branch_chains_fit_a_default_thread() {
        assert_eq!(outcome(&elif_chain(1171, "")), "ok");
        assert_eq!(outcome(&elif_chain(1172, "")), "too deep");
        assert_eq!(outcome(&elif_chain(1170, "else:\n pass\n")), "ok");
        assert_eq!(outcome(&elif_chain(1171, "else:\n pass\n")), "too deep");
        for keyword in ["if", "while"] {
            assert_eq!(outcome(&nested_blocks(keyword, 99, "pass")), "ok");
            assert_eq!(outcome(&nested_blocks(keyword, 100, "pass")), "lex error");
            assert_eq!(
                outcome(&format!(
                    "{keyword} {}:\n pass\n",
                    "(".repeat(58) + "x" + &")".repeat(58)
                )),
                "ok"
            );
            assert_eq!(
                outcome(&format!(
                    "{keyword} {}:\n pass\n",
                    "(".repeat(59) + "x" + &")".repeat(59)
                )),
                "too deep"
            );
        }
        let inner = |count: usize| format!("y = {}x{}", "(".repeat(count), ")".repeat(count));
        assert_eq!(outcome(&nested_blocks("if", 90, &inner(36))), "ok");
        assert_eq!(outcome(&nested_blocks("if", 90, &inner(37))), "too deep");
    }

    fn nested_matches(depth: usize, body: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let pad = " ".repeat(2 * level);
            source = format!("{source}{pad}match x:\n{pad} case 1:\n");
        }
        format!("{source}{}{body}\n", " ".repeat(2 * depth))
    }

    fn match_subject(
        prefix: &str,
        opening: &str,
        closing: &str,
        suffix: &str,
        depth: usize,
    ) -> String {
        format!(
            "match {prefix}{}x{}{suffix}:\n case 1:\n  pass\n",
            opening.repeat(depth),
            closing.repeat(depth)
        )
    }

    #[test]
    fn deepest_accepted_match_chains_fit_a_default_thread() {
        assert_eq!(outcome(&nested_matches(49, "pass")), "ok");
        assert_eq!(outcome(&nested_matches(50, "pass")), "lex error");
        let subjects = [
            ("", "(", ")", "", 58),
            ("", "f(", ")", "", 69),
            ("*", "f(", ")", ",", 69),
            ("", "[", "]", "", 55),
            ("", "x | (", ")", "", 58),
            ("", "x < (", ")", "", 53),
            ("", "f(a=", ")", "", 58),
        ];
        for (prefix, opening, closing, suffix, accepted) in subjects {
            for (depth, expected) in [(accepted, "ok"), (accepted + 1, "too deep")] {
                let source = match_subject(prefix, opening, closing, suffix, depth);
                assert_eq!(outcome(&source), expected, "{source:?}");
            }
        }
        let inner = |opening: &str, closing: &str, count: usize| {
            format!("y = {}x{}", opening.repeat(count), closing.repeat(count))
        };
        let cases = [(49, "(", ")", 44), (25, "f(", ")", 61), (10, "(", ")", 56)];
        for (levels, opening, closing, accepted) in cases {
            for (count, expected) in [(accepted, "ok"), (accepted + 1, "too deep")] {
                let source = nested_matches(levels, &inner(opening, closing, count));
                assert_eq!(outcome(&source), expected, "{levels} {count}");
            }
        }
    }

    fn case_group_pattern(inner: &str, depth: usize) -> String {
        format!(
            "match x:\n case {}{inner}{}:\n  pass\n",
            "(".repeat(depth),
            ")".repeat(depth)
        )
    }

    #[test]
    fn deepest_accepted_group_pattern_chains_fit_a_default_thread() {
        for inner in ["x", "a.b", "1", "_", "x as y"] {
            for (depth, expected) in [(200, "ok"), (201, "lex error")] {
                let source = case_group_pattern(inner, depth);
                assert_eq!(outcome(&source), expected, "{source:?}");
            }
        }
        for inner in ["x =", "x.", "1 |", "x as"] {
            for depth in [40, 100, 156, 200] {
                let source = case_group_pattern(inner, depth);
                assert_eq!(outcome(&source), "invalid syntax", "{source:?}");
            }
        }
    }

    fn case_nested(open: &str, inner: &str, close: &str, depth: usize) -> String {
        format!(
            "match x:\n case {}{inner}{}:\n  pass\n",
            open.repeat(depth),
            close.repeat(depth)
        )
    }

    #[test]
    fn deepest_accepted_sequence_pattern_chains_fit_a_default_thread() {
        for (open, inner, close, deepest, next) in [
            ("[", "x", "]", 169, "too deep"),
            ("[", "", "]", 169, "too deep"),
            ("[", "x as y", "]", 169, "too deep"),
            ("[*a, ", "x", "]", 169, "too deep"),
            ("(", "x,", "),", 200, "lex error"),
            ("[(", "x,", "),]", 98, "too deep"),
            ("([", "x", "],)", 98, "too deep"),
        ] {
            for (depth, expected) in [(deepest, "ok"), (deepest + 1, next)] {
                let source = case_nested(open, inner, close, depth);
                assert_eq!(outcome(&source), expected, "{source:?}");
            }
        }
    }

    #[test]
    fn deepest_accepted_mapping_and_class_pattern_chains_fit_a_default_thread() {
        for (open, inner, close, deepest, next) in [
            ("{1: ", "x", "}", 169, "too deep"),
            ("{1: ", "{**x}", "}", 169, "too deep"),
            ("{1: ", "{1: x, **r}", "}", 168, "too deep"),
            ("C(", "x", ")", 197, "too deep"),
            ("C(a=", "x", ")", 169, "too deep"),
            ("C(y, a=", "x", ")", 169, "too deep"),
            ("C(y, ", "x", ")", 197, "too deep"),
            ("a.b.C(", "x", ")", 197, "too deep"),
            ("{1: C(a=", "x", ")}", 84, "too deep"),
            ("C({1: ", "x", "})", 91, "too deep"),
            ("{1: [", "x", "]}", 84, "too deep"),
            ("C((", "x", "))", 100, "lex error"),
            ("C([", "x", "])", 91, "too deep"),
            ("{1: [C(a=(", "x", "))]}", 45, "too deep"),
        ] {
            for (depth, expected) in [(deepest, "ok"), (deepest + 1, next)] {
                let source = case_nested(open, inner, close, depth);
                assert_eq!(outcome(&source), expected, "{source:?}");
            }
        }
    }

    fn headers_chain(header: &str, depth: usize, body: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            source = format!("{source}{}{header}\n", " ".repeat(level));
        }
        format!("{source}{}{body}\n", " ".repeat(depth))
    }

    fn try_chain(depth: usize, body: &str, closing: &str) -> String {
        let mut source = headers_chain("try:", depth, body);
        for level in (0..depth).rev() {
            let pad = " ".repeat(level);
            source = format!("{source}{pad}{closing}\n{pad} pass\n");
        }
        source
    }

    fn try_in_handler_chain(depth: usize, body: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let pad = " ".repeat(level);
            source = format!("{source}{pad}try:\n{pad} pass\n{pad}except A:\n");
        }
        format!("{source}{}{body}\n", " ".repeat(depth))
    }

    fn mixed_chain(depth: usize, body: &str) -> String {
        let headers = ["for x in y:", "with a as b:", "try:", "if x:", "while x:"];
        let mut source = String::new();
        for level in 0..depth {
            let header = headers[level % headers.len()];
            source = format!("{source}{}{header}\n", " ".repeat(level));
        }
        source = format!("{source}{}{body}\n", " ".repeat(depth));
        for level in (0..depth).rev() {
            if level % headers.len() == 2 {
                let pad = " ".repeat(level);
                source = format!("{source}{pad}finally:\n{pad} pass\n");
            }
        }
        source
    }

    #[test]
    fn deepest_accepted_loop_and_try_chains_fit_a_default_thread() {
        for header in [
            "for x in y:",
            "async for x in y:",
            "with x:",
            "with (x as y, z):",
            "async with x as y:",
        ] {
            assert_eq!(outcome(&headers_chain(header, 99, "pass")), "ok");
            assert_eq!(outcome(&headers_chain(header, 100, "pass")), "lex error");
        }
        for closing in ["finally:", "except A:", "except* A as e:", "except A, B:"] {
            assert_eq!(outcome(&try_chain(99, "pass", closing)), "ok");
            assert_eq!(outcome(&try_chain(100, "pass", closing)), "lex error");
        }
        assert_eq!(outcome(&try_in_handler_chain(99, "pass")), "ok");
        assert_eq!(outcome(&mixed_chain(99, "pass")), "ok");
        let inner = |count: usize| format!("y = {}x{}", "(".repeat(count), ")".repeat(count));
        let combos = [
            (
                headers_chain("for x in y:", 90, &inner(36)),
                headers_chain("for x in y:", 90, &inner(37)),
            ),
            (
                headers_chain("with x:", 90, &inner(36)),
                headers_chain("with x:", 90, &inner(37)),
            ),
            (
                try_chain(90, &inner(36), "finally:"),
                try_chain(90, &inner(37), "finally:"),
            ),
            (
                try_in_handler_chain(99, &inner(29)),
                try_in_handler_chain(99, &inner(30)),
            ),
            (mixed_chain(90, &inner(36)), mixed_chain(90, &inner(37))),
        ];
        for (accepted, refused) in combos {
            assert_eq!(outcome(&accepted), "ok");
            assert_eq!(outcome(&refused), "too deep");
        }
        let shapes = [
            ("for x in ", "(", "y", ")", ":\n    pass", 58),
            ("for ", "(", "x", ")", " in y:\n    pass", 59),
            ("with ", "(", "x", ")", ":\n    pass", 59),
            ("with (", "(", "x", ")", " as y):\n    pass", 58),
            ("with x as ", "(", "y", ")", ":\n    pass", 59),
            ("try:\n    pass\nexcept ", "(", "A", ")", ":\n    pass", 58),
            ("try:\n    pass\nexcept* ", "(", "A", ")", ":\n    pass", 58),
            (
                "try:\n    pass\nexcept ",
                "(A, ",
                "B",
                ")",
                ", C:\n    pass",
                56,
            ),
            ("for x in ", "(a, ", "y", ")", ":\n    pass", 56),
        ];
        for (pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok");
            assert_eq!(outcome(&wrapped(parts, accepted + 1)), "too deep");
        }
    }

    fn decorated_chain(depth: usize, body: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let pad = " ".repeat(level);
            source = format!("{source}{pad}@d\n{pad}def f():\n");
        }
        format!("{source}{}{body}\n", " ".repeat(depth))
    }

    #[test]
    fn deepest_accepted_definition_chains_fit_a_default_thread() {
        for header in [
            "def f():",
            "async def f(a, b=1, *c, **d) -> int:",
            "class C:",
            "class C(A, k=1):",
        ] {
            assert_eq!(outcome(&headers_chain(header, 99, "pass")), "ok");
            assert_eq!(outcome(&headers_chain(header, 100, "pass")), "lex error");
        }
        assert_eq!(outcome(&decorated_chain(99, "pass")), "ok");
        assert_eq!(outcome(&decorated_chain(100, "pass")), "lex error");
        let mut mixed = String::new();
        for level in 0..99 {
            let header = if level % 2 == 0 {
                "def f():"
            } else {
                "class C:"
            };
            mixed = format!("{mixed}{}{header}\n", " ".repeat(level));
        }
        assert_eq!(outcome(&format!("{mixed}{}pass\n", " ".repeat(99))), "ok");
        let inner = |count: usize| format!("y = {}x{}", "(".repeat(count), ")".repeat(count));
        for header in ["def f():", "class C:"] {
            assert_eq!(outcome(&headers_chain(header, 90, &inner(32))), "ok");
            assert_eq!(outcome(&headers_chain(header, 90, &inner(33))), "too deep");
        }
        let shapes = [
            ("def f(a=", "(", "x", ")", "): pass", 58),
            ("def f(a: ", "(", "x", ")", "): pass", 58),
            ("def f() -> ", "(", "x", ")", ": pass", 58),
            ("def f(*, a=", "(", "x", ")", "): pass", 58),
            ("async def f(a=", "(", "x", ")", "): pass", 58),
            ("def f(a=", "lambda: ", "x", "", "): pass", 586),
            ("def f(a=", "lambda x=", "y", ": x", "): pass", 167),
            ("@", "(", "x", ")", "\ndef f(): pass", 58),
            ("@", "f(", "x", ")", "\ndef f(): pass", 69),
            ("@", "(", "x", ")", "\nclass C: pass", 58),
            ("class C(", "(", "x", ")", "): pass", 58),
            ("class C(", "f(", "x", ")", "): pass", 69),
            ("class C(k=", "(", "x", ")", "): pass", 58),
        ];
        for (pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok");
            assert_eq!(outcome(&wrapped(parts, accepted + 1)), "too deep");
        }
    }

    #[test]
    fn deepest_accepted_type_parameter_chains_fit_a_default_thread() {
        let shapes = [
            ("def f[T: ", "(", "x", ")", "](): pass", 58),
            ("def f[T = ", "(", "x", ")", "](): pass", 58),
            ("def f[*Ts = *", "(", "x", ")", "](): pass", 58),
            ("def f[**P = ", "(", "x", ")", "](): pass", 58),
            ("class C[T: ", "(", "x", ")", "]: pass", 58),
            ("type X[T: ", "(", "x", ")", "] = int", 58),
            ("type X[T] = ", "(", "x", ")", "", 58),
            ("def f[T: ", "f(", "x", ")", "](): pass", 69),
            ("def f[T: ", "lambda: ", "x", "", "](): pass", 586),
            ("def f[T: ", "[", "x", "]", "](): pass", 55),
        ];
        for (pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok");
            assert_eq!(outcome(&wrapped(parts, accepted + 1)), "too deep");
        }
    }

    #[test]
    fn deepest_accepted_target_and_comprehension_chains_fit_a_default_thread() {
        let shapes = [
            ("[0 for ", "(", "x", ")", " in y]", 59, "too deep"),
            ("[0 for ", "[", "x", "]", " in y]", 56, "too deep"),
            ("[0 for ", "(a, ", "b", ")", " in y]", 56, "too deep"),
            ("[0 for ", "[a, ", "b", "]", " in y]", 56, "too deep"),
            ("[0 for ", "(", "x", ",)", " in y]", 59, "too deep"),
            ("[0 for ", "(*a, ", "b", ")", " in y]", 56, "too deep"),
            ("[0 for ", "f(", "x", ")", ".a in y]", 69, "too deep"),
            ("[0 for ", "a[", "x", "]", ".b in y]", 65, "too deep"),
            ("[0 for ", "[", "x", "]", ".a in y]", 56, "too deep"),
            ("[0 for ", "(", "x", ")", ".a in y]", 59, "too deep"),
            ("[0 for ", "f(a=", "x", ")", ".b in y]", 59, "too deep"),
            ("[0 for ", "f(*", "x", ")", ".b in y]", 62, "too deep"),
            ("[0 for ", "f(**", "x", ")", ".b in y]", 59, "too deep"),
            ("[0 for ", "a[1:", "x", "]", ".b in y]", 65, "too deep"),
            (
                "[0 for ",
                "f(lambda: ",
                "x",
                ")",
                ".b in y]",
                62,
                "too deep",
            ),
            ("[0 for ", "(a.b, ", "c.d", ")", " in y]", 56, "too deep"),
            ("", "[x for x in ", "y", "]", "", 66, "too deep"),
            ("", "(x for x in ", "y", ")", "", 66, "too deep"),
            ("", "{x for x in ", "y", "}", "", 66, "too deep"),
            ("", "{k: v for k in ", "y", "}", "", 66, "too deep"),
            ("", "[", "x for x in y", "]", "", 56, "too deep"),
            ("", "x | [x for x in ", "x", "]", "", 65, "too deep"),
            ("", "[x for x in y if x | ", "x", "]", "", 66, "too deep"),
            ("", "[x for x in y if [", "x", "]]", "", 30, "too deep"),
        ];
        for (pre, open, mid, close, post, accepted, next) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok");
            assert_eq!(outcome(&wrapped(parts, accepted + 1)), next);
        }
    }

    #[test]
    fn deepest_accepted_assignment_chains_fit_a_default_thread() {
        let shapes = [
            ("", "(", "a", ")", ": int", 60),
            ("", "(", "a", ")", " += 1", 60),
            ("", "[", "a", "]", " = 1", 56),
            ("", "(a, ", "b", ")", " = 1", 56),
            ("", "(*a, ", "b", ")", " = 1", 56),
            ("", "f(", "x", ")", ".a = 1", 70),
            ("", "a[", "x", "]", " = 1", 66),
            ("", "a[(", "x", ")]", " = 1", 31),
            ("", "f(a=", "x", ")", ".b = 1", 59),
            ("a = ", "(", "x", ")", "", 59),
            ("a = ", "[", "x", "]", "", 56),
            ("a = ", "(yield ", "x", ")", "", 56),
            ("a = ", "x ** ", "x", "", "", 587),
            ("a: ", "(", "x", ")", "", 58),
            ("a: ", "f(", "x", ")", "", 69),
            ("a: ", "-", "x", "", "", 588),
            ("a += ", "(", "x", ")", "", 58),
            ("return ", "(", "x", ")", "", 58),
            ("return ", "f(", "x", ")", "", 69),
        ];
        for (pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok");
            assert_eq!(outcome(&wrapped(parts, accepted + 1)), "too deep");
        }
    }

    #[test]
    fn deepest_accepted_single_and_del_target_chains_fit_a_default_thread() {
        let shapes = [
            (TargetRule::DelTarget, "", "(a.b, ", "c.d", ")", "", 57),
            (TargetRule::DelTarget, "", "[a.b, ", "c.d", "]", "", 57),
            (TargetRule::DelTarget, "", "(", "x", ")", "", 59),
            (TargetRule::DelTarget, "", "[", "x", "]", "", 57),
            (TargetRule::DelTarget, "", "(", "x", ",)", "", 59),
            (TargetRule::DelTarget, "", "f(", "x", ")", ".a", 70),
            (TargetRule::DelTarget, "", "a[", "x", "]", "", 66),
            (TargetRule::SingleTarget, "", "(", "x", ")", "", 59),
            (TargetRule::SingleTarget, "", "f(", "x", ")", ".a", 70),
        ];
        for (rule, pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            for (depth, expected) in [(accepted, "ok"), (accepted + 1, "too deep")] {
                let source = wrapped(parts, depth);
                let found = tokenize(source.as_bytes())
                    .ok()
                    .map(|tokens| parse_rule(source.as_bytes(), &tokens, Rule::Target(rule)));
                let shown = match found {
                    Some(Ok(Some(_))) => "ok",
                    Some(Ok(None)) => "no match",
                    Some(Err(ParseError::TooDeep { .. })) => "too deep",
                    Some(Err(ParseError::InvalidSyntax { .. } | ParseError::TooLarge)) => "error",
                    None => "lex error",
                };
                assert_eq!(shown, expected, "{source:?}");
            }
        }
    }

    #[test]
    fn deepest_accepted_simple_statement_chains_fit_a_default_thread() {
        let shapes = [
            ("del ", "(", "a", ")", "", 59),
            ("del ", "[", "a", "]", "", 56),
            ("del ", "(a, ", "b", ")", "", 56),
            ("del ", "f(", "x", ")", ".a", 70),
            ("del ", "a[", "x", "]", "", 66),
            ("del ", "a[1:", "x", "]", "", 66),
            ("del ", "a[(", "x", ")]", "", 31),
            ("del ", "f(a=", "x", ")", ".b", 59),
            ("del ", "f(*", "x", ")", ".b", 62),
            ("del ", "f(lambda: ", "x", ")", ".b", 62),
            ("assert ", "(", "x", ")", "", 58),
            ("assert ", "[", "x", "]", "", 56),
            ("assert ", "f(", "x", ")", "", 69),
            ("assert ", "-", "x", "", "", 588),
            ("assert ", "x ** ", "x", "", "", 588),
            ("assert ", "lambda: ", "x", "", "", 588),
            ("assert ", "x if y else ", "x", "", "", 588),
            ("assert x, ", "(", "x", ")", "", 58),
            ("assert x, ", "f(", "x", ")", "", 69),
            ("assert ", "x < (", "x", ")", "", 53),
            ("assert ", "x | (", "x", ")", "", 58),
            ("assert ", "(yield ", "x", ")", "", 56),
            ("yield ", "(", "x", ")", "", 58),
            ("yield ", "f(", "x", ")", "", 69),
            ("yield ", "(yield ", "x", ")", "", 55),
            ("yield from ", "(", "x", ")", "", 58),
            ("yield from ", "(yield from ", "x", ")", "", 61),
            ("yield ", "[", "x", "]", "", 55),
            ("yield ", "-", "x", "", "", 587),
            ("yield ", "x, (", "x", ")", "", 55),
            ("type X = ", "(", "x", ")", "", 58),
            ("type X = ", "f(", "x", ")", "", 69),
            ("type X = ", "[", "x", "]", "", 56),
            ("type X = ", "(yield ", "x", ")", "", 56),
            ("type X = ", "-", "x", "", "", 588),
        ];
        for (pre, open, mid, close, post, accepted) in shapes {
            let parts = [pre, open, mid, close, post];
            assert_eq!(outcome(&wrapped(parts, accepted)), "ok", "{parts:?}");
            assert_eq!(
                outcome(&wrapped(parts, accepted + 1)),
                "too deep",
                "{parts:?}"
            );
        }
    }

    #[test]
    fn deepest_accepted_fstring_chains_fit_a_default_thread() {
        let shapes = [
            ("f\"{", "}\"", 49),
            ("f\"{", "=}\"", 49),
            ("f\"{x:{", "}}\"", 44),
            ("f\"{(", ")}\"", 27),
            ("f\"{f(", ")}\"", 29),
            ("f\"{[", "]}\"", 26),
            ("f\"{(yield ", ")}\"", 26),
            ("f\"{x | (", ")}\"", 27),
            ("f\"{x < (", ")}\"", 25),
            ("f\"{ 'a' \"a\" f'{", "}'}\"", 24),
        ];
        for (opening, closing, depth) in shapes {
            assert_eq!(outcome(&enclosed(opening, closing, depth)), "ok");
            assert_eq!(outcome(&enclosed(opening, closing, depth + 1)), "too deep");
        }
    }

    #[test]
    fn deepest_accepted_tstring_chains_fit_a_default_thread() {
        let shapes = [
            ("t\"{", "}\"", 49),
            ("t\"{", "=}\"", 49),
            ("t\"{x:{", "}}\"", 44),
            ("t\"{(", ")}\"", 27),
            ("t\"{f(", ")}\"", 29),
            ("t\"{[", "]}\"", 26),
            ("t\"{(yield ", ")}\"", 26),
            ("t\"{x | (", ")}\"", 27),
            ("t\"{x < (", ")}\"", 25),
            ("t\"{ f'a' f'{", "}'}\"", 24),
        ];
        for (opening, closing, depth) in shapes {
            assert_eq!(outcome(&enclosed(opening, closing, depth)), "ok");
            assert_eq!(outcome(&enclosed(opening, closing, depth + 1)), "too deep");
        }
    }

    #[test]
    fn thousands_of_parentheses_are_refused() {
        assert_eq!(outcome(&nested(200)), "too deep");
        assert_eq!(outcome(&nested(5000)), "lex error");
    }

    #[test]
    fn thousands_of_unary_minus_are_refused() {
        assert_eq!(outcome(&prefixed("-", 5000)), "too deep");
    }

    #[test]
    fn thousands_of_inversions_are_refused() {
        assert_eq!(outcome(&prefixed("~", 5000)), "too deep");
    }

    #[test]
    fn thousands_of_not_are_refused() {
        assert_eq!(outcome(&prefixed("not ", 5000)), "too deep");
    }

    #[test]
    fn thousands_of_conditional_expressions_are_refused() {
        assert_eq!(outcome(&prefixed("x if x else ", 5000)), "too deep");
    }

    #[test]
    fn thousands_of_powers_are_refused() {
        assert_eq!(outcome(&prefixed("x ** ", 5000)), "too deep");
    }

    #[test]
    fn thousands_of_await_are_refused() {
        assert_eq!(outcome(&prefixed("await ", 5000)), "invalid syntax");
    }

    #[test]
    fn long_attribute_chain_is_accepted() {
        assert_eq!(outcome(&format!("a{}\n", ".b".repeat(5000))), "ok");
    }

    #[test]
    fn long_sum_is_accepted() {
        assert_eq!(outcome(&prefixed("x + ", 5000)), "ok");
    }

    #[test]
    fn nested_parentheses_inside_a_long_sum_are_refused() {
        let inner = nested(200);
        assert_eq!(outcome(&format!("x + {inner}")), "too deep");
    }

    #[test]
    fn empty_range_ends_at_the_last_solid_token() {
        let source = "x\ny\n";
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            panic!("lex error");
        };
        let Ok(state) = start_parser(&tokens) else {
            panic!("start error");
        };
        assert_eq!(end_offset(&state, 0, 0), 0);
        assert_eq!(end_offset(&state, 1, 1), 1);
        assert_eq!(end_offset(&state, 2, 2), 1);
        assert_eq!(end_offset(&state, 3, 3), 3);
        assert_eq!(end_offset(&state, 4, 4), 3);
        assert_eq!(end_offset(&state, 2, 3), 3);
    }
}
