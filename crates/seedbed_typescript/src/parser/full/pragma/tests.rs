use super::{PragmaIssue, first, issues};

fn ranges(src: &str) -> alloc::vec::Vec<(u16, &str)> {
    issues(src.as_bytes())
        .into_iter()
        .map(|issue| {
            let (code, span) = match issue {
                PragmaIssue::InvalidReference(s) => (1084, s),
                PragmaIssue::InvalidMode(s) => (1453, s),
                PragmaIssue::DuplicateModule(s) => (2458, s),
            };
            (code, &src[span.start..span.stop])
        })
        .collect()
}

#[test]
fn stops_at_the_first_token_or_trivia_error() {
    assert_eq!(
        ranges("#!/bin/ts\n/*x*/  /// <reference />\nlet x;\n/// <reference />"),
        [(1084, "/// <reference />")]
    );
    assert_eq!(
        ranges("/// <reference />\n/*"),
        [(1084, "/// <reference />")]
    );
    for src in [
        "/// <reference/>",
        "/// <reference\u{200b}/>",
        "/* /// <reference /> */",
        "//// <reference />",
        "/// <reference lib='b'>",
        "let x;\n/// <reference />",
    ] {
        assert!(first(src.as_bytes()).is_none());
    }
}

#[test]
fn values_preserve_case_and_utf8_byte_ranges() {
    assert_eq!(
        ranges("\u{feff}///\u{2003}<ReFeReNcE tYPeS = '🍐π' resolution-MODE='IMPORT'/>"),
        [(1453, "🍐π")]
    );
    for src in [
        "/// <reference types='' resolution-mode=''/>",
        "/// <reference types='a' resolution-mode='import'/>",
        "/// <reference types='a' resolution-mode='require'/>",
        "/// <reference no-default-lib='true' types='a' resolution-mode='bad'/>",
        "/// <reference /> path='x'",
        "/// <reference path=unquoted path='π'/>",
    ] {
        assert!(first(src.as_bytes()).is_none());
    }
    let invalid = "/// <reference \u{85}path='x'/>";
    assert_eq!(ranges(invalid), [(1084, invalid)]);
}

#[test]
fn duplicate_module_is_reset_by_an_empty_name() {
    let module = "/// <amd-module name='M'/>";
    let empty = "/// <amd-module name=''/>";
    let src = [module, "/// <amd-dependency path='a'/>", empty, module].join("\n");
    assert_eq!(ranges(&src), [(2458, empty)]);
}

#[test]
fn first_seen_kind_groups_all_of_its_diagnostics_first() {
    let module = "/// <amd-module name='M'/>";
    let valid = "/// <reference path='x'/>";
    let bad = "/// <reference />";
    let mode = "/// <reference types='Z' resolution-mode='nil'/>";
    let src = [module, bad, module, mode, module].join("\n");
    assert_eq!(
        ranges(&src),
        [(2458, module), (2458, module), (1084, bad), (1453, "Z")]
    );
    let src = [valid, module, module, mode, bad].join("\u{2028}");
    assert_eq!(ranges(&src), [(1453, "Z"), (1084, bad), (2458, module)]);
    assert!(matches!(
        first(src.as_bytes()),
        Some(PragmaIssue::InvalidMode(_))
    ));
}
