use crate::token::TokenKind;

pub(super) type Entry = (TokenKind, u8, u8, u8);

pub(super) fn tails(first: u8) -> &'static [Entry] {
    match first {
        b'!' => &TAILS_33,
        b'%' => &TAILS_37,
        b'&' => &TAILS_38,
        b'(' => &TAILS_40,
        b')' => &TAILS_41,
        b'*' => &TAILS_42,
        b'+' => &TAILS_43,
        b',' => &TAILS_44,
        b'-' => &TAILS_45,
        b'.' => &TAILS_46,
        b'/' => &TAILS_47,
        b':' => &TAILS_58,
        b';' => &TAILS_59,
        b'<' => &TAILS_60,
        b'=' => &TAILS_61,
        b'>' => &TAILS_62,
        b'?' => &TAILS_63,
        b'@' => &TAILS_64,
        b'[' => &TAILS_91,
        b']' => &TAILS_93,
        b'^' => &TAILS_94,
        b'{' => &TAILS_123,
        b'|' => &TAILS_124,
        b'}' => &TAILS_125,
        b'~' => &TAILS_126,
        _ => &EMPTY,
    }
}

const EMPTY: [Entry; 0] = [];
const TAILS_33: [Entry; 3] = [
    (TokenKind::StrictNotEqual, b'=', b'=', 0),
    (TokenKind::NotEqual, b'=', 0, 0),
    (TokenKind::Bang, 0, 0, 0),
];
const TAILS_37: [Entry; 2] = [
    (TokenKind::PercentAssign, b'=', 0, 0),
    (TokenKind::Percent, 0, 0, 0),
];
const TAILS_38: [Entry; 4] = [
    (TokenKind::LogicalAndAssign, b'&', b'=', 0),
    (TokenKind::LogicalAnd, b'&', 0, 0),
    (TokenKind::AmpersandAssign, b'=', 0, 0),
    (TokenKind::Ampersand, 0, 0, 0),
];
const TAILS_40: [Entry; 1] = [(TokenKind::LeftParen, 0, 0, 0)];
const TAILS_41: [Entry; 1] = [(TokenKind::RightParen, 0, 0, 0)];
const TAILS_42: [Entry; 4] = [
    (TokenKind::PowerAssign, b'*', b'=', 0),
    (TokenKind::Power, b'*', 0, 0),
    (TokenKind::StarAssign, b'=', 0, 0),
    (TokenKind::Star, 0, 0, 0),
];
const TAILS_43: [Entry; 3] = [
    (TokenKind::Increment, b'+', 0, 0),
    (TokenKind::PlusAssign, b'=', 0, 0),
    (TokenKind::Plus, 0, 0, 0),
];
const TAILS_44: [Entry; 1] = [(TokenKind::Comma, 0, 0, 0)];
const TAILS_45: [Entry; 3] = [
    (TokenKind::Decrement, b'-', 0, 0),
    (TokenKind::MinusAssign, b'=', 0, 0),
    (TokenKind::Minus, 0, 0, 0),
];
const TAILS_46: [Entry; 2] = [
    (TokenKind::Ellipsis, b'.', b'.', 0),
    (TokenKind::Dot, 0, 0, 0),
];
const TAILS_47: [Entry; 2] = [
    (TokenKind::SlashAssign, b'=', 0, 0),
    (TokenKind::Slash, 0, 0, 0),
];
const TAILS_58: [Entry; 1] = [(TokenKind::Colon, 0, 0, 0)];
const TAILS_59: [Entry; 1] = [(TokenKind::Semicolon, 0, 0, 0)];
const TAILS_60: [Entry; 5] = [
    (TokenKind::LeftShiftAssign, b'<', b'=', 0),
    (TokenKind::LessSlash, b'/', 0, 0),
    (TokenKind::LessEqual, b'=', 0, 0),
    (TokenKind::LeftShift, b'<', 0, 0),
    (TokenKind::Less, 0, 0, 0),
];
const TAILS_61: [Entry; 4] = [
    (TokenKind::StrictEqual, b'=', b'=', 0),
    (TokenKind::EqualEqual, b'=', 0, 0),
    (TokenKind::Arrow, b'>', 0, 0),
    (TokenKind::Equal, 0, 0, 0),
];
const TAILS_62: [Entry; 6] = [
    (TokenKind::UnsignedRightShiftAssign, b'>', b'>', b'='),
    (TokenKind::UnsignedRightShift, b'>', b'>', 0),
    (TokenKind::RightShiftAssign, b'>', b'=', 0),
    (TokenKind::GreaterEqual, b'=', 0, 0),
    (TokenKind::RightShift, b'>', 0, 0),
    (TokenKind::Greater, 0, 0, 0),
];
const TAILS_63: [Entry; 4] = [
    (TokenKind::NullishAssign, b'?', b'=', 0),
    (TokenKind::QuestionDot, b'.', 0, 0),
    (TokenKind::Nullish, b'?', 0, 0),
    (TokenKind::Question, 0, 0, 0),
];
const TAILS_64: [Entry; 1] = [(TokenKind::At, 0, 0, 0)];
const TAILS_91: [Entry; 1] = [(TokenKind::LeftBracket, 0, 0, 0)];
const TAILS_93: [Entry; 1] = [(TokenKind::RightBracket, 0, 0, 0)];
const TAILS_94: [Entry; 2] = [
    (TokenKind::CaretAssign, b'=', 0, 0),
    (TokenKind::Caret, 0, 0, 0),
];
const TAILS_123: [Entry; 1] = [(TokenKind::LeftBrace, 0, 0, 0)];
const TAILS_124: [Entry; 4] = [
    (TokenKind::LogicalOrAssign, b'|', b'=', 0),
    (TokenKind::LogicalOr, b'|', 0, 0),
    (TokenKind::BarAssign, b'=', 0, 0),
    (TokenKind::Bar, 0, 0, 0),
];
const TAILS_125: [Entry; 1] = [(TokenKind::RightBrace, 0, 0, 0)];
const TAILS_126: [Entry; 1] = [(TokenKind::Tilde, 0, 0, 0)];
