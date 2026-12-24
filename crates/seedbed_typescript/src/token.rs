use alloc::vec::Vec;

use crate::text::Span;

#[derive(Clone, Copy)]
pub enum TriviaKind {
    Space,
    LineTerminator,
    LineComment,
    BlockComment { has_line_break: bool },
    Hashbang,
}

#[derive(Clone, Copy)]
pub struct Trivia {
    pub kind: TriviaKind,
    pub span: Span,
}

#[derive(Clone, Copy)]
pub enum Mode {
    Ts,
    Tsx,
}

#[derive(Clone, Copy)]
pub enum Goal {
    Normal,
    Regex,
    TypeDelimiter,
    JsxTag,
    TemplateStart,
    TemplateContinuation,
    TaggedTemplateContinuation,
    JsxChild,
    JsxAttribute,
    JsdocNamepath,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    Identifier,
    PrivateIdentifier,
    NumericLiteral,
    BigIntLiteral,
    StringLiteral,
    Regex,
    KwBreak,
    KwCase,
    KwCatch,
    KwClass,
    KwConst,
    KwContinue,
    KwDebugger,
    KwDefault,
    KwDelete,
    KwDo,
    KwElse,
    KwEnum,
    KwExport,
    KwExtends,
    KwFalse,
    KwFinally,
    KwFor,
    KwFunction,
    KwIf,
    KwImport,
    KwIn,
    KwInstanceof,
    KwNew,
    KwNull,
    KwReturn,
    KwSuper,
    KwSwitch,
    KwThis,
    KwThrow,
    KwTrue,
    KwTry,
    KwTypeof,
    KwVar,
    KwVoid,
    KwWhile,
    KwWith,
    KwImplements,
    KwInterface,
    KwLet,
    KwPackage,
    KwPrivate,
    KwProtected,
    KwPublic,
    KwStatic,
    KwYield,
    KwAbstract,
    KwAccessor,
    KwAs,
    KwAsserts,
    KwAssert,
    KwAny,
    KwAsync,
    KwAwait,
    KwBoolean,
    KwConstructor,
    KwDeclare,
    KwGet,
    KwInfer,
    KwIntrinsic,
    KwIs,
    KwKeyof,
    KwModule,
    KwNamespace,
    KwNever,
    KwOut,
    KwReadonly,
    KwRequire,
    KwNumber,
    KwObject,
    KwSatisfies,
    KwSet,
    KwString,
    KwSymbol,
    KwType,
    KwUndefined,
    KwUnique,
    KwUnknown,
    KwUsing,
    KwFrom,
    KwGlobal,
    KwBigint,
    KwOverride,
    KwOf,
    KwDefer,
    LeftParen,
    RightParen,
    LeftBrace,
    RightBrace,
    LeftBracket,
    RightBracket,
    Comma,
    Colon,
    Semicolon,
    Dot,
    Ellipsis,
    Question,
    QuestionDot,
    At,
    Backtick,
    Hash,
    Less,
    LessSlash,
    Greater,
    LessEqual,
    GreaterEqual,
    EqualEqual,
    NotEqual,
    StrictEqual,
    StrictNotEqual,
    Arrow,
    Plus,
    Minus,
    Star,
    Power,
    Slash,
    Percent,
    Increment,
    Decrement,
    LeftShift,
    RightShift,
    UnsignedRightShift,
    Ampersand,
    Bar,
    Caret,
    Bang,
    Tilde,
    LogicalAnd,
    LogicalOr,
    Nullish,
    Equal,
    PlusAssign,
    MinusAssign,
    StarAssign,
    PowerAssign,
    SlashAssign,
    PercentAssign,
    LeftShiftAssign,
    RightShiftAssign,
    UnsignedRightShiftAssign,
    AmpersandAssign,
    BarAssign,
    CaretAssign,
    LogicalAndAssign,
    LogicalOrAssign,
    NullishAssign,
    NoSubstitutionTemplateLiteral,
    TemplateHead,
    TemplateMiddle,
    TemplateTail,
    JsxText,
    JsxTextAllWhiteSpaces,
    JsdocNamepath,
    Eof,
}

#[derive(Clone, Copy)]
pub struct TokenFlags {
    pub fixed: bool,
    pub braced: bool,
}

pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub leading: Vec<Trivia>,
    pub goal: Goal,
    pub flags: TokenFlags,
}

impl Token {
    #[must_use]
    pub fn preceding_line_break(&self) -> bool {
        let mut i = 0;
        while i < self.leading.len() {
            let has_break = match self.leading[i].kind {
                TriviaKind::LineTerminator => true,
                TriviaKind::BlockComment { has_line_break } => has_line_break,
                TriviaKind::Space | TriviaKind::LineComment | TriviaKind::Hashbang => false,
            };
            if has_break {
                return true;
            }
            i += 1;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::{Goal, Span, Token, TokenFlags, TokenKind, Trivia, TriviaKind};

    #[test]
    fn hashbang_needs_a_separate_terminator_for_a_line_break() {
        let mut token = Token {
            kind: TokenKind::Eof,
            span: Span { start: 2, stop: 2 },
            leading: alloc::vec![Trivia {
                kind: TriviaKind::Hashbang,
                span: Span { start: 0, stop: 2 },
            }],
            goal: Goal::Normal,
            flags: TokenFlags {
                fixed: false,
                braced: false,
            },
        };
        assert!(!token.preceding_line_break());
        token.leading.push(Trivia {
            kind: TriviaKind::LineTerminator,
            span: Span { start: 2, stop: 4 },
        });
        token.span = Span { start: 4, stop: 4 };
        assert!(token.preceding_line_break());
    }
}
