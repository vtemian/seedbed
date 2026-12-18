use crate::token::TokenKind;

pub(crate) fn keyword(source: &[u8], start: usize, end: usize) -> TokenKind {
    if !matches!(end - start, 2..=8) {
        return TokenKind::Name;
    }
    match source[start] {
        b'F' => one(source, start, end, b"False", TokenKind::KwFalse),
        b'N' => one(source, start, end, b"None", TokenKind::KwNone),
        b'T' => one(source, start, end, b"True", TokenKind::KwTrue),
        b'a' => keyword_a(source, start, end),
        b'b' => one(source, start, end, b"break", TokenKind::KwBreak),
        b'c' => keyword_c(source, start, end),
        b'd' => keyword_d(source, start, end),
        b'e' => keyword_e(source, start, end),
        b'f' => keyword_f(source, start, end),
        b'g' => one(source, start, end, b"global", TokenKind::KwGlobal),
        b'i' => keyword_i(source, start, end),
        b'l' => one(source, start, end, b"lambda", TokenKind::KwLambda),
        b'n' => keyword_n(source, start, end),
        b'o' => one(source, start, end, b"or", TokenKind::KwOr),
        b'p' => one(source, start, end, b"pass", TokenKind::KwPass),
        b'r' => keyword_r(source, start, end),
        b't' => one(source, start, end, b"try", TokenKind::KwTry),
        b'w' => keyword_w(source, start, end),
        b'y' => one(source, start, end, b"yield", TokenKind::KwYield),
        _ => TokenKind::Name,
    }
}

fn one(source: &[u8], start: usize, end: usize, word: &[u8], kind: TokenKind) -> TokenKind {
    if word_is(source, start, end, word) {
        kind
    } else {
        TokenKind::Name
    }
}

fn keyword_a(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"and") {
        TokenKind::KwAnd
    } else if word_is(source, start, end, b"as") {
        TokenKind::KwAs
    } else if word_is(source, start, end, b"assert") {
        TokenKind::KwAssert
    } else if word_is(source, start, end, b"async") {
        TokenKind::KwAsync
    } else {
        one(source, start, end, b"await", TokenKind::KwAwait)
    }
}

fn keyword_c(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"class") {
        TokenKind::KwClass
    } else {
        one(source, start, end, b"continue", TokenKind::KwContinue)
    }
}

fn keyword_d(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"def") {
        TokenKind::KwDef
    } else {
        one(source, start, end, b"del", TokenKind::KwDel)
    }
}

fn keyword_e(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"elif") {
        TokenKind::KwElif
    } else if word_is(source, start, end, b"else") {
        TokenKind::KwElse
    } else {
        one(source, start, end, b"except", TokenKind::KwExcept)
    }
}

fn keyword_f(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"finally") {
        TokenKind::KwFinally
    } else if word_is(source, start, end, b"for") {
        TokenKind::KwFor
    } else {
        one(source, start, end, b"from", TokenKind::KwFrom)
    }
}

fn keyword_i(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"if") {
        TokenKind::KwIf
    } else if word_is(source, start, end, b"import") {
        TokenKind::KwImport
    } else if word_is(source, start, end, b"in") {
        TokenKind::KwIn
    } else {
        one(source, start, end, b"is", TokenKind::KwIs)
    }
}

fn keyword_n(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"nonlocal") {
        TokenKind::KwNonlocal
    } else {
        one(source, start, end, b"not", TokenKind::KwNot)
    }
}

fn keyword_r(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"raise") {
        TokenKind::KwRaise
    } else {
        one(source, start, end, b"return", TokenKind::KwReturn)
    }
}

fn keyword_w(source: &[u8], start: usize, end: usize) -> TokenKind {
    if word_is(source, start, end, b"while") {
        TokenKind::KwWhile
    } else {
        one(source, start, end, b"with", TokenKind::KwWith)
    }
}

fn word_is(source: &[u8], start: usize, end: usize, word: &[u8]) -> bool {
    if end - start != word.len() {
        return false;
    }
    let mut index = 0;
    while index < word.len() {
        if source[start + index] != word[index] {
            return false;
        }
        index += 1;
    }
    true
}
