use seedbed_python::dispatch::ExpressionRule1;
use seedbed_python::{NodeId, Rule, RuleValue, TextRange, Token, TokenKind, Tree};
use seedbed_python::{check, parse_rule, tokenize};

use crate::Ast;
use crate::string::{Piece, Strings, append};

struct Segment {
    start: usize,
    origin: TextRange,
    kept: bool,
}

pub struct Annotation {
    ast: Ast,
    segments: Vec<Segment>,
    rewritten: Option<TextRange>,
    indented: bool,
}

impl Annotation {
    pub(crate) fn read(strings: &Strings<'_>, range: TextRange) -> Option<Self> {
        let pieces = strings.pieces(range);
        let verbatim = strings.is_one_literal(range) && pieces.iter().all(|piece| piece.is_kept());
        let (text, segments) = decode(strings.source, &pieces);
        let parenthesized = verbatim && is_triple_quoted(strings.source, range);
        let indented = !parenthesized && is_indented(&text);
        let (tokens, tree) = parse(&text)?;
        Some(Self {
            ast: Ast::new(text, tokens, tree),
            segments,
            rewritten: (!verbatim).then_some(range),
            indented,
        })
    }

    #[must_use]
    pub fn ast(&self) -> &Ast {
        &self.ast
    }

    #[must_use]
    pub fn is_indented(&self) -> bool {
        self.indented
    }

    #[must_use]
    pub fn rewritten(&self) -> Option<TextRange> {
        self.rewritten
    }

    #[must_use]
    pub fn range(&self, id: NodeId) -> TextRange {
        self.place(self.ast.range(id))
    }

    #[must_use]
    pub fn place(&self, range: TextRange) -> TextRange {
        let start = self.origin(range.start);
        if range.end <= range.start {
            return TextRange { start, end: start };
        }
        let end = self.origin_end(range.end);
        TextRange { start, end }
    }

    fn origin(&self, offset: usize) -> usize {
        self.segment(offset).map_or(0, |segment| {
            if segment.kept {
                return segment.origin.start + (offset - segment.start);
            }
            segment.origin.start
        })
    }

    fn origin_end(&self, offset: usize) -> usize {
        self.segment(offset - 1).map_or(0, |segment| {
            if segment.kept {
                return segment.origin.start + (offset - segment.start);
            }
            segment.origin.end
        })
    }

    fn segment(&self, offset: usize) -> Option<&Segment> {
        let after = self
            .segments
            .partition_point(|segment| segment.start <= offset);
        self.segments.get(after.checked_sub(1)?)
    }
}

fn decode(source: &str, pieces: &[Piece]) -> (String, Vec<Segment>) {
    let mut text = String::new();
    let mut segments = Vec::new();
    for piece in pieces {
        let start = text.len();
        append(&mut text, source, piece);
        if text.len() > start {
            segments.push(Segment {
                start,
                origin: piece.range,
                kept: piece.is_kept(),
            });
        }
    }
    (text, segments)
}

fn is_triple_quoted(source: &str, range: TextRange) -> bool {
    let literal = source.get(range.start..range.end).unwrap_or_default();
    let quoted = literal.trim_start_matches(|letter: char| letter.is_ascii_alphabetic());
    quoted.starts_with(r#"""""#) || quoted.starts_with("'''")
}

fn is_indented(text: &str) -> bool {
    let first = text.split(['\n', '\r']).find(|line| {
        let content = line.trim_start();
        !content.is_empty() && !content.starts_with('#')
    });
    first.is_some_and(|line| line.starts_with([' ', '\t']))
}

fn parse(text: &str) -> Option<(Vec<Token>, Tree)> {
    let tokens = expression_tokens(text)?;
    let source = text.as_bytes();
    let rule = Rule::Expression1(ExpressionRule1::Expression);
    let found = parse_rule(source, &tokens, rule).ok()??;
    let RuleValue::Node(root) = found.value else {
        return None;
    };
    if found.end != last_end(&tokens) {
        return None;
    }
    let mut tree = found.tree;
    tree.root = root;
    check(source, &tokens, &tree).ok()?;
    Some((tokens, tree))
}

fn expression_tokens(text: &str) -> Option<Vec<Token>> {
    let wrapped = format!("({text}\n)");
    let close = wrapped.len() - 1;
    let tokens = tokenize(wrapped.as_bytes()).ok()?;
    let inside = tokens.into_iter().skip(1);
    let inside = inside.filter(|token| token.range.start < close - 1 || is_last(token.kind));
    let inside: Vec<Token> = inside.map(|token| unwrapped(&token, text.len())).collect();
    if text.ends_with('\\') && !ends_in_comment(&inside, text.len()) {
        return None;
    }
    Some(inside)
}

fn ends_in_comment(tokens: &[Token], length: usize) -> bool {
    tokens
        .iter()
        .any(|token| token.kind == TokenKind::Comment && token.range.end == length)
}

fn is_last(kind: TokenKind) -> bool {
    kind == TokenKind::EndOfFile
}

fn unwrapped(token: &Token, length: usize) -> Token {
    Token {
        kind: token.kind,
        range: TextRange {
            start: (token.range.start - 1).min(length),
            end: (token.range.end - 1).min(length),
        },
    }
}

fn last_end(tokens: &[Token]) -> usize {
    let significant = tokens.iter().rev().find(|token| {
        !matches!(
            token.kind,
            TokenKind::EndOfFile | TokenKind::Comment | TokenKind::NonLogicalNewline
        )
    });
    significant.map_or(0, |token| token.range.end)
}
