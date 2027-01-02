use crate::{CssAttribute, CssPosition, Token, attribute_step, namespace_bound, selector_step};
use alloc::vec::Vec;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssSelectorIssue {
    InvalidAttribute,
    UnknownNamespace,
    InvalidSelector,
    InvalidPseudo,
}

#[derive(Clone, Copy)]
pub struct CssSelectorDiagnostic {
    pub issue: CssSelectorIssue,
    pub token: Token,
}

#[derive(Clone, Copy)]
pub struct CssAttributeCursor {
    pub phase: CssAttribute,
    pub saved: Token,
}

pub fn advance_attribute(
    source: &[u8],
    names: &[Vec<u32>],
    cursor: CssAttributeCursor,
    t: Token,
) -> Result<CssAttributeCursor, CssSelectorDiagnostic> {
    let next = attribute_step(source, cursor.phase, t);
    if next == CssAttribute::Invalid {
        return Err(CssSelectorDiagnostic {
            issue: CssSelectorIssue::InvalidAttribute,
            token: t,
        });
    }
    let saved = cursor.saved;
    if cursor.phase == CssAttribute::Bar
        && next == CssAttribute::After
        && !namespace_bound(source, saved.start, saved.stop, names)
    {
        return Err(CssSelectorDiagnostic {
            issue: CssSelectorIssue::UnknownNamespace,
            token: saved,
        });
    }
    let first = cursor.phase == CssAttribute::Start && next == CssAttribute::Bare;
    Ok(CssAttributeCursor {
        phase: next,
        saved: if first { t } else { saved },
    })
}

#[derive(Clone, Copy)]
pub struct CssSelectorCursor {
    pub phase: CssPosition,
    pub saved: Token,
}

pub fn advance_selector(
    source: &[u8],
    names: &[Vec<u32>],
    cursor: CssSelectorCursor,
    t: Token,
) -> Result<CssSelectorCursor, CssSelectorDiagnostic> {
    let next = selector_step(source, cursor.phase, t);
    if next == CssPosition::Invalid {
        return Err(CssSelectorDiagnostic {
            issue: CssSelectorIssue::InvalidSelector,
            token: t,
        });
    }
    let saved = cursor.saved;
    if cursor.phase == CssPosition::NamedBar
        && next == CssPosition::Compound
        && !namespace_bound(source, saved.start, saved.stop, names)
    {
        return Err(CssSelectorDiagnostic {
            issue: CssSelectorIssue::UnknownNamespace,
            token: saved,
        });
    }
    let first = next == CssPosition::TypeName && cursor.phase != CssPosition::TypeName;
    Ok(CssSelectorCursor {
        phase: next,
        saved: if first { t } else { saved },
    })
}

#[cfg(test)]
mod tests {
    use super::{
        CssAttribute, CssAttributeCursor, CssPosition, CssSelectorCursor, CssSelectorDiagnostic,
        CssSelectorIssue,
    };
    use crate::{
        CssKind, advance_attribute, advance_selector, attribute_complete, selector_complete,
        tokenize,
    };
    use alloc::vec;
    use alloc::vec::Vec;

    fn read(text: &str, names: &[Vec<u32>]) -> Result<bool, CssSelectorDiagnostic> {
        let source = text.as_bytes();
        let tokens = tokenize(source);
        let mut cursor = CssAttributeCursor {
            phase: CssAttribute::Start,
            saved: tokens[0],
        };
        for t in tokens {
            if t.kind != CssKind::Eof {
                cursor = advance_attribute(source, names, cursor, t)?;
            }
        }
        Ok(attribute_complete(cursor.phase))
    }

    #[test]
    fn report_the_original_namespace_range() {
        let text = "  \\73 vg/**/|/**/href";
        let d = read(text, &[]).unwrap_err();
        assert!(d.issue == CssSelectorIssue::UnknownNamespace);
        assert_eq!((d.token.start, d.token.stop), (2, 8));
        assert!(read(text, &[vec![115, 118, 103]]).is_ok_and(core::convert::identity));
        assert!(read("SVG|x", &[vec![115, 118, 103]]).is_err());
    }

    #[test]
    fn avoid_resolution_for_matchers_wildcards_and_empty_prefixes() {
        for text in ["x|=y", "x/**/|/**/=y", "*|x", "|x", "s=i", "|x|=y"] {
            assert!(read(text, &[]).is_ok_and(core::convert::identity), "{text}");
        }
        let d = read("é| x", &[]).unwrap_err();
        assert!(d.issue == CssSelectorIssue::InvalidAttribute);
        assert_eq!((d.token.start, d.token.stop), (3, 4));
    }

    fn selector(text: &str, names: &[Vec<u32>]) -> Result<bool, CssSelectorDiagnostic> {
        let source = text.as_bytes();
        let tokens = tokenize(source);
        let mut cursor = CssSelectorCursor {
            phase: CssPosition::Start,
            saved: tokens[0],
        };
        for t in tokens {
            if t.kind != CssKind::Eof {
                cursor = advance_selector(source, names, cursor, t)?;
            }
        }
        Ok(selector_complete(cursor.phase))
    }

    #[test]
    fn keep_the_last_type_prefix_across_comments() {
        let names = [vec![115, 118, 103]];
        let text = "é > \\73 vg/**/|/**/a";
        assert!(selector(text, &names).is_ok_and(core::convert::identity));
        let d = selector(text, &[]).unwrap_err();
        assert!(d.issue == CssSelectorIssue::UnknownNamespace);
        assert_eq!((d.token.start, d.token.stop), (5, 11));
        let d = selector("svg|a SVG|*", &names).unwrap_err();
        assert!(d.issue == CssSelectorIssue::UnknownNamespace);
        assert_eq!((d.token.start, d.token.stop), (6, 9));
    }

    #[test]
    fn distinguish_type_prefixes_from_column_combinators() {
        for text in ["a||b", "a|||b", "*||a", "a|/**/|*", ".x |b", "|*", "*|a"] {
            assert!(
                selector(text, &[]).is_ok_and(core::convert::identity),
                "{text}"
            );
        }
        let d = selector("é| a", &[]).unwrap_err();
        assert!(d.issue == CssSelectorIssue::InvalidSelector);
        assert_eq!((d.token.start, d.token.stop), (3, 4));
        assert!(selector(".x|b", &[]).is_err());
        assert!(selector("a | |b", &[]).is_err());
    }
}
