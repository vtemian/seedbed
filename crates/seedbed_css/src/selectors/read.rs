use crate::{
    CssKind, CssPseudo, CssSelectorDiagnostic, CssSelectorIssue, CssSubject, Token,
    name_prefix_end, pseudo_role, pseudo_step,
};

#[derive(Clone, Copy)]
pub struct CssPseudoContext {
    pub subject: CssSubject,
    pub real_only: bool,
    pub inside_has: bool,
}

fn token_role(source: &[u8], t: Token, double: bool) -> Option<CssPseudo> {
    if t.kind == CssKind::Ident {
        if double && name_prefix_end(source, t.start, t.stop, b"-webkit-").is_some() {
            return Some(CssPseudo::Element);
        }
        return pseudo_role(source, t.start, t.stop);
    }
    if t.kind == CssKind::Function && t.start < t.stop {
        return pseudo_role(source, t.start, t.stop - 1);
    }
    None
}

pub fn read_pseudo(
    source: &[u8],
    t: Token,
    double: bool,
    context: CssPseudoContext,
) -> Result<(CssPseudo, CssSubject), CssSelectorDiagnostic> {
    let bad = CssSelectorDiagnostic {
        issue: CssSelectorIssue::InvalidPseudo,
        token: t,
    };
    let Some(role) = token_role(source, t, double) else {
        return Err(bad);
    };
    if context.inside_has && role == CssPseudo::Relational {
        return Err(bad);
    }
    let functional = t.kind == CssKind::Function;
    match pseudo_step(context.subject, role, double, functional, context.real_only) {
        Some(next) => Ok((role, next)),
        None => Err(bad),
    }
}

#[cfg(test)]
mod tests {
    use super::{CssPseudo as P, CssPseudoContext, CssSelectorIssue, CssSubject as S, read_pseudo};
    use crate::{CssKind, Token, tokenize};

    const ROOT: CssPseudoContext = CssPseudoContext {
        subject: S::Real,
        real_only: false,
        inside_has: false,
    };

    fn read(text: &str, double: bool) -> Option<(P, S)> {
        let source = text.as_bytes();
        read_pseudo(source, tokenize(source)[0], double, ROOT).ok()
    }

    #[test]
    fn escaped_function_names_and_legacy_elements() {
        assert!(read("H\\61 s(", false) == Some((P::Relational, S::Real)));
        assert!(read("beFOR\\65", false) == Some((P::Generated, S::Generated)));
        assert!(read("highlight(", true) == Some((P::Highlight, S::Leaf)));
        for text in [
            "before(",
            "highlight(",
            "hover(",
            "is",
            "unknown",
            "#hover",
            "",
        ] {
            assert!(read(text, false).is_none(), "{text}");
        }
        let t = Token {
            kind: CssKind::Function,
            start: 0,
            stop: 0,
        };
        assert!(read_pseudo(b"", t, false, ROOT).is_err());
    }

    #[test]
    fn webkit_compatibility_is_limited_to_nonfunctional_elements() {
        for text in [
            "-webkit-",
            "-WebKit-x",
            "-we\\62 kit-xyz",
            "-webkit-α",
            "-webkit-autofill",
        ] {
            assert!(read(text, true) == Some((P::Element, S::Leaf)), "{text}");
        }
        let long = alloc::format!("-webkit-{}", "x".repeat(300));
        assert!(read(&long, true) == Some((P::Element, S::Leaf)));
        assert!(read("-webkit-autofill", false) == Some((P::Ordinary, S::Real)));
        assert!(read("-webkit-x", false).is_none());
        assert!(read("-webkit-x(", true).is_none());
        assert!(read("-webki-x", true).is_none());
    }

    #[test]
    fn nested_has_reports_the_function_token() {
        let source = "é:H\\61 s(div)".as_bytes();
        let t = tokenize(source)[2];
        let context = CssPseudoContext {
            real_only: true,
            inside_has: true,
            ..ROOT
        };
        let d = read_pseudo(source, t, false, context)
            .map(|_| ())
            .unwrap_err();
        assert!(d.issue == CssSelectorIssue::InvalidPseudo);
        assert_eq!((d.token.start, d.token.stop), (3, 10));
    }
}
