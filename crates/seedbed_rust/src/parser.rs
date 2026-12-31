use crate::InitialTerminal::{
    CloseBrace, CloseParen, Eof, KeywordFn, NameMain, OpenBrace, OpenParen,
};
use crate::{InitialError, Span, Token, demand_initial, tokenize_initial};
use alloc::vec::Vec;

pub struct InitialFunction {
    pub keyword: Span,
    pub name: Span,
    pub parameters: Span,
    pub body: Span,
}

impl InitialFunction {
    #[must_use]
    pub fn span(&self) -> Span {
        Span {
            start: self.keyword.start,
            stop: self.body.stop,
        }
    }
}

pub struct InitialFile {
    pub tokens: Vec<Token>,
    pub item: InitialFunction,
    pub eof: Span,
}

impl InitialFile {
    #[must_use]
    pub fn span(&self) -> Span {
        Span {
            start: 0,
            stop: self.eof.stop,
        }
    }
}

pub fn parse_initial(src: &[u8], limit: usize) -> Result<InitialFile, InitialError> {
    let tokens = match tokenize_initial(src, limit) {
        Ok(ts) => ts,
        Err(e) => return Err(InitialError::Lexical(e)),
    };
    let (keyword, pos) = demand_initial(src, &tokens, 0, KeywordFn)?;
    let (name, pos) = demand_initial(src, &tokens, pos, NameMain)?;
    let (lp, pos) = demand_initial(src, &tokens, pos, OpenParen)?;
    let (rp, pos) = demand_initial(src, &tokens, pos, CloseParen)?;
    let (lb, pos) = demand_initial(src, &tokens, pos, OpenBrace)?;
    let (rb, pos) = demand_initial(src, &tokens, pos, CloseBrace)?;
    let (eof, _) = demand_initial(src, &tokens, pos, Eof)?;
    let item = InitialFunction {
        keyword,
        name,
        parameters: Span {
            start: lp.start,
            stop: rp.stop,
        },
        body: Span {
            start: lb.start,
            stop: rb.stop,
        },
    };
    Ok(InitialFile { tokens, item, eof })
}

#[cfg(test)]
mod tests {
    use super::{InitialFile, InitialFunction, Span, parse_initial};
    use crate::InitialError::{Expected, Lexical};
    use crate::InitialTerminal::{
        CloseBrace, CloseParen, Eof, KeywordFn, NameMain, OpenBrace, OpenParen,
    };
    use crate::{InitialError, LexIssue, TokenKind, token_span};

    fn text<'a>(src: &'a [u8], s: &Span) -> &'a [u8] {
        &src[usize::try_from(s.start).unwrap()..usize::try_from(s.stop).unwrap()]
    }

    #[test]
    fn function_tree_retains_original_bytes() {
        assert_eq!(size_of::<InitialFunction>(), 32);
        assert_eq!(
            size_of::<InitialFile>(),
            size_of::<super::Vec<super::Token>>() + 40
        );
        let src = "\u{feff}#!λ\r\n/*α*/fn//x\r\nmain (/**/) { /* /*π*/ */ } //z";
        let Ok(file) = parse_initial(src.as_bytes(), usize::MAX) else {
            panic!("expected a file");
        };
        let bytes = src.as_bytes();
        let f = &file.item;
        assert_eq!(text(bytes, &file.span()), bytes);
        assert_eq!(
            text(bytes, &f.span()),
            "fn//x\r\nmain (/**/) { /* /*π*/ */ }".as_bytes()
        );
        assert_eq!(text(bytes, &f.keyword), b"fn");
        assert_eq!(text(bytes, &f.name), b"main");
        assert_eq!(text(bytes, &f.parameters), b"(/**/)");
        assert_eq!(text(bytes, &f.body), "{ /* /*π*/ */ }".as_bytes());
        assert_eq!(text(bytes, &file.eof), b"");
        assert_eq!(usize::try_from(file.eof.start).unwrap(), bytes.len());
        assert!(matches!(file.tokens[0].kind, TokenKind::Bom));
        assert!(matches!(file.tokens[1].kind, TokenKind::Shebang));
        assert!(matches!(file.tokens.last().unwrap().kind, TokenKind::Eof));
        let mut start = 0;
        for i in 0..file.tokens.len() {
            let (lo, hi) = token_span(&file.tokens, i).unwrap();
            assert_eq!(lo, start);
            start = hi;
        }
        assert_eq!(start, file.eof.stop);
    }

    fn error(src: &[u8], limit: usize) -> InitialError {
        let Err(e) = parse_initial(src, limit) else {
            panic!("expected a refusal");
        };
        e
    }

    #[test]
    fn first_mismatch_in_the_initial_grammar() {
        let refuse = |src: &[u8]| error(src, usize::MAX);
        assert!(matches!(
            refuse(b""),
            Expected(KeywordFn, Span { start: 0, stop: 0 })
        ));
        assert!(matches!(
            refuse(b"///x\nfn main() {}"),
            Expected(KeywordFn, Span { start: 0, stop: 4 })
        ));
        assert!(matches!(
            refuse(b"fn f(){}"),
            Expected(NameMain, Span { start: 3, stop: 4 })
        ));
        assert!(matches!(
            refuse(b"fn main{}"),
            Expected(OpenParen, Span { start: 7, stop: 8 })
        ));
        assert!(matches!(
            refuse(b"fn main(]"),
            Expected(CloseParen, Span { start: 8, stop: 9 })
        ));
        assert!(matches!(
            refuse(b"fn main()[]"),
            Expected(OpenBrace, Span { start: 9, stop: 10 })
        ));
        assert!(matches!(
            refuse(b"fn main(){\r\n"),
            Expected(
                CloseBrace,
                Span {
                    start: 12,
                    stop: 12
                }
            )
        ));
        assert!(matches!(
            refuse(b"fn main() {}x"),
            Expected(
                Eof,
                Span {
                    start: 12,
                    stop: 13
                }
            )
        ));
    }

    #[test]
    fn collection_precedes_grammar() {
        assert!(parse_initial(b"fn main() {}", 9).is_ok());
        for (src, limit, lo, hi) in [
            (b"fn main() {}".as_slice(), 8, 12, 12),
            (b")/*", 9, 1, 3),
            (b"fn main() {}\xff", 0, 12, 13),
            ("fn λ(){}".as_bytes(), 9, 3, 5),
        ] {
            let Lexical(e) = error(src, limit) else {
                panic!("expected a scanner error");
            };
            assert_eq!((e.start, e.stop), (lo, hi));
            assert!(matches!(
                (lo, hi, e.issue),
                (12, 12, LexIssue::TokenLimit)
                    | (1, 3, LexIssue::Unterminated(_))
                    | (12, 13, LexIssue::InvalidUtf8)
                    | (3, 5, LexIssue::Unsupported)
            ));
        }
    }
}
