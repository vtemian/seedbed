use crate::identifier::peek;
use crate::priority::trivia;
use crate::{
    CssKind as K, CssPosition as P, CssPseudo, CssPseudoContext, CssSelectorCursor,
    CssSelectorDiagnostic, CssSelectorIssue, CssSubject, Token, advance_selector, read_pseudo,
};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
pub struct CssSelectorMember {
    pub cursor: CssSelectorCursor,
    pub context: CssPseudoContext,
}

fn after_colon(p: P) -> bool {
    matches!(p, P::Colon | P::DoubleColon)
}

fn ampersand(source: &[u8], t: Token) -> bool {
    matches!(t.kind, K::Delim) && peek(source, t.start).value == 38
}

fn member_allows(source: &[u8], m: CssSelectorMember, t: Token, nesting: bool) -> bool {
    if matches!(m.context.subject, CssSubject::Real) {
        return nesting || !ampersand(source, t);
    }
    let p = m.cursor.phase;
    trivia(t.kind) || after_colon(p) || (p != P::Gap && t.kind == K::Colon)
}

pub fn advance_member(
    source: &[u8],
    names: &[Vec<u32>],
    m: CssSelectorMember,
    t: Token,
    nesting: bool,
) -> Result<(CssSelectorMember, Option<CssPseudo>), CssSelectorDiagnostic> {
    match advance_selector(source, names, m.cursor, t) {
        Err(d) => Err(d),
        Ok(cursor) => {
            if !member_allows(source, m, t, nesting) {
                return Err(CssSelectorDiagnostic {
                    issue: CssSelectorIssue::InvalidSelector,
                    token: t,
                });
            }
            let p = m.cursor.phase;
            if after_colon(p) && cursor.phase == P::Compound {
                return match read_pseudo(source, t, p == P::DoubleColon, m.context) {
                    Err(d) => Err(d),
                    Ok((role, subject)) => {
                        let context = CssPseudoContext {
                            subject,
                            ..m.context
                        };
                        Ok((CssSelectorMember { cursor, context }, Some(role)))
                    }
                };
            }
            Ok((CssSelectorMember { cursor, ..m }, None))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CssPseudo, CssPseudoContext, CssSelectorCursor, CssSelectorDiagnostic, CssSelectorIssue,
        CssSelectorMember, CssSubject as S, K, P, advance_member,
    };
    use crate::tokenize;

    const ROOT: CssPseudoContext = CssPseudoContext {
        subject: S::Real,
        real_only: false,
        inside_has: false,
    };

    fn read(
        text: &str,
        context: CssPseudoContext,
        nesting: bool,
    ) -> Result<(S, Option<CssPseudo>), CssSelectorDiagnostic> {
        let source = text.as_bytes();
        let tokens = tokenize(source);
        let cursor = CssSelectorCursor {
            phase: P::Start,
            saved: tokens[0],
        };
        let mut m = CssSelectorMember { cursor, context };
        let mut role = None;
        for t in tokens {
            if t.kind != K::Eof {
                (m, role) = advance_member(source, &[], m, t, nesting)?;
            }
        }
        Ok((m.context.subject, role))
    }

    #[test]
    fn only_adjacent_pseudos_after_pseudo_elements() {
        for text in [
            ".x ::before:hover",
            ":before/**/:hover",
            "::befor\\65 :hover",
        ] {
            assert!(
                read(text, ROOT, false).ok() == Some((S::Generated, Some(CssPseudo::Action))),
                "{text}"
            );
        }
        assert!(
            read(":before::marker", ROOT, false).ok() == Some((S::Leaf, Some(CssPseudo::Marker)))
        );
        assert!(
            read("x::before:where(", ROOT, false).ok()
                == Some((S::Generated, Some(CssPseudo::Forgiving)))
        );
        assert!(read("::details-content:checked", ROOT, false).is_ok());
        for text in [
            "::before.x",
            "::before .x",
            "::before/**/ :hover",
            "::befor\\65  :hover",
            "::details-content > a",
            "::before#id",
            "::before[",
            "::before&",
        ] {
            assert!(read(text, ROOT, true).is_err(), "{text}");
        }
    }

    #[test]
    fn nesting_is_an_explicit_extension() {
        for text in ["&", "a&&.x", ".x > &", "&:hover"] {
            assert!(read(text, ROOT, false).is_err(), "{text}");
            assert!(read(text, ROOT, true).is_ok(), "{text}");
        }
        assert!(read("&type", ROOT, true).is_err());
        assert!(read("\\&", ROOT, false).is_ok());
        let d = read("é&", ROOT, false).map(|_| ()).unwrap_err();
        assert!(d.issue == CssSelectorIssue::InvalidSelector);
        assert_eq!((d.token.start, d.token.stop), (2, 3));
    }

    #[test]
    fn restrictions_survive_compounds_and_combinators() {
        let context = CssPseudoContext {
            real_only: true,
            inside_has: true,
            ..ROOT
        };
        for text in ["a + :before", ".x :has(", ":hover:/**/has(", "::marker"] {
            let d = read(text, context, false).map(|_| ()).unwrap_err();
            assert!(d.issue == CssSelectorIssue::InvalidPseudo, "{text}");
        }
        let inherited = CssPseudoContext {
            subject: S::Generated,
            ..context
        };
        assert!(read(" :hover ", inherited, false).is_ok());
        assert!(read("::marker", inherited, false).is_err());
        assert!(read(".x", inherited, false).is_err());
    }
}
