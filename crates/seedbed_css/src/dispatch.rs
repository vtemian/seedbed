use crate::priority::trivia;
use crate::{CssBranch, CssKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssAction {
    Shift,
    Close,
    CloseBlock,
    EndAtRule,
    Separator,
    Value,
    Priority,
    Start,
}

fn component_close(top: CssBranch) -> Option<CssKind> {
    match top {
        CssBranch::FunctionValue | CssBranch::Parens => Some(CssKind::CloseParen),
        CssBranch::Brackets => Some(CssKind::CloseBracket),
        CssBranch::Curly => Some(CssKind::CloseBrace),
        CssBranch::Stylesheet
        | CssBranch::AtRule
        | CssBranch::QualifiedRule
        | CssBranch::Block
        | CssBranch::Declaration
        | CssBranch::Value
        | CssBranch::Important
        | CssBranch::Invalid => None,
    }
}

fn nested_body(top: CssBranch, parent: CssBranch) -> bool {
    matches!(
        top,
        CssBranch::Block | CssBranch::Declaration | CssBranch::Value | CssBranch::Important
    ) || parent == CssBranch::Block
}

#[must_use]
pub fn action(top: CssBranch, parent: CssBranch, kind: CssKind) -> CssAction {
    if let Some(close) = component_close(top) {
        return if kind == close {
            CssAction::Close
        } else {
            CssAction::Shift
        };
    }
    let nested = nested_body(top, parent);
    let close_block = kind == CssKind::CloseBrace && nested;
    let semi = kind == CssKind::Semicolon;
    let end_at_rule = semi && top == CssBranch::AtRule;
    let separator = semi && nested;
    let value = kind == CssKind::Colon && top == CssBranch::Declaration;
    let candidate = kind == CssKind::Delim && top == CssBranch::Value;
    let list = top == CssBranch::Stylesheet || top == CssBranch::Block;
    let marker = kind == CssKind::Cdo || kind == CssKind::Cdc;
    let start = list && !trivia(kind) && (nested || !marker);
    if close_block {
        CssAction::CloseBlock
    } else if end_at_rule {
        CssAction::EndAtRule
    } else if separator {
        CssAction::Separator
    } else if value {
        CssAction::Value
    } else if candidate {
        CssAction::Priority
    } else if start {
        CssAction::Start
    } else {
        CssAction::Shift
    }
}

#[must_use]
pub fn open_group(top: CssBranch, kind: CssKind) -> Option<CssBranch> {
    match kind {
        CssKind::Function => Some(CssBranch::FunctionValue),
        CssKind::OpenParen => Some(CssBranch::Parens),
        CssKind::OpenBracket => Some(CssBranch::Brackets),
        CssKind::OpenBrace => {
            if matches!(
                top,
                CssBranch::AtRule | CssBranch::QualifiedRule | CssBranch::Invalid
            ) {
                Some(CssBranch::Block)
            } else {
                Some(CssBranch::Curly)
            }
        }
        CssKind::Bom
        | CssKind::Whitespace
        | CssKind::Comment
        | CssKind::Ident
        | CssKind::AtKeyword
        | CssKind::Hash
        | CssKind::IdHash
        | CssKind::String
        | CssKind::BadString
        | CssKind::Url
        | CssKind::BadUrl
        | CssKind::Delim
        | CssKind::Number
        | CssKind::Percentage
        | CssKind::Dimension
        | CssKind::Cdo
        | CssKind::Cdc
        | CssKind::Colon
        | CssKind::Semicolon
        | CssKind::Comma
        | CssKind::CloseParen
        | CssKind::CloseBracket
        | CssKind::CloseBrace
        | CssKind::Eof => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{CssAction as A, CssBranch as B, CssKind as K, action, open_group};

    #[test]
    fn components_shield_outer_items() {
        assert!(action(B::FunctionValue, B::Value, K::Semicolon) == A::Shift);
        assert!(action(B::Brackets, B::Block, K::CloseBrace) == A::Shift);
        assert!(action(B::Brackets, B::Block, K::CloseBracket) == A::Close);
        assert!(action(B::Curly, B::Value, K::CloseBrace) == A::Close);
        assert!(open_group(B::QualifiedRule, K::OpenBrace) == Some(B::Block));
        assert!(open_group(B::Value, K::OpenBrace) == Some(B::Curly));
        assert!(open_group(B::Curly, K::Function) == Some(B::FunctionValue));
        assert!(open_group(B::Parens, K::CloseParen).is_none());
    }

    #[test]
    fn block_and_stylesheet_boundaries() {
        assert!(action(B::Stylesheet, B::Stylesheet, K::Cdo) == A::Shift);
        assert!(action(B::Block, B::QualifiedRule, K::Cdo) == A::Start);
        assert!(action(B::Block, B::AtRule, K::Comment) == A::Shift);
        assert!(action(B::AtRule, B::Block, K::Semicolon) == A::EndAtRule);
        assert!(action(B::Declaration, B::Block, K::Colon) == A::Value);
        assert!(action(B::Value, B::Declaration, K::Delim) == A::Priority);
        assert!(action(B::Value, B::Declaration, K::Semicolon) == A::Separator);
        assert!(action(B::Important, B::Declaration, K::CloseBrace) == A::CloseBlock);
        assert!(action(B::AtRule, B::Stylesheet, K::CloseBrace) == A::Shift);
    }
}
