#[cfg(test)]
mod tests {
    use seedbed_css::CssBranch::{self, AtRule, Block, Declaration, Invalid, QualifiedRule};
    use seedbed_css::CssNodeKind::Branch;
    use seedbed_css::parse_checked;

    fn items(source: &str, nested: bool, expected: &[(CssBranch, &str)]) {
        let rows = parse_checked(source.as_bytes()).unwrap();
        let mut i = if nested {
            rows.iter().rposition(|r| r.kind == Branch(Block)).unwrap()
        } else {
            rows.len() - 1
        };
        let first = rows[i].first;
        let mut want = expected.iter().rev();
        while i > first {
            let child = rows[i - 1];
            if let Branch(kind) = child.kind {
                let (branch, text) = want.next().unwrap();
                assert_eq!(&source[child.start..child.stop], *text, "{source}");
                assert!(kind == *branch, "{text} in {source}");
            }
            i = child.first;
        }
        assert_eq!(i, first);
        assert!(want.next().is_none(), "{source}");
    }

    #[test]
    fn custom_property_rule_ambiguity() {
        for ambiguous in ["--x:hover { }", "--x:hover { ] }"] {
            let body = format!(".a {{ }} {ambiguous} .b {{ }}");
            items(
                &body,
                false,
                &[
                    (QualifiedRule, ".a { }"),
                    (Invalid, ambiguous),
                    (QualifiedRule, ".b { }"),
                ],
            );
            let value = format!("{ambiguous} .b {{ }}");
            items(
                &format!("div {{ {body}}}"),
                true,
                &[(QualifiedRule, ".a { }"), (Declaration, &value)],
            );
        }
    }

    #[test]
    fn invalid_nested_rules_keep_the_next_sibling() {
        items(
            ".a { .b <::::invalid::::> {} & .c {} }",
            true,
            &[
                (QualifiedRule, ".b <::::invalid::::> {}"),
                (QualifiedRule, "& .c {}"),
            ],
        );
    }

    #[test]
    fn at_rule_in_declaration_list() {
        for (outer, decl) in [
            ("div", "color: green"),
            ("@page", "margin-top: 20px"),
            ("@font-face", "font-family: myfont"),
        ] {
            for at in ["@at {}", "@at at;"] {
                items(
                    &format!("{outer} {{ {at} {decl}; }}"),
                    true,
                    &[(AtRule, at), (Declaration, decl)],
                );
            }
        }
    }

    #[test]
    fn var_with_blocks() {
        let after = "background-color:rgb(1, 1, 1)";
        for decl in ["color:var(--x)", "color:{var(--x)}", "color: { var(--x) }"] {
            items(
                &format!(".a {{ {decl}; {after}; }}"),
                true,
                &[(Declaration, decl), (Declaration, after)],
            );
        }
        items(
            &format!(".a {{ color:var(--x) {{ }}; {after}; }}"),
            true,
            &[(QualifiedRule, "color:var(--x) { }"), (Declaration, after)],
        );
        items(
            &format!(".a {{ color:{{ }} var(--x); {after}; }}"),
            true,
            &[
                (QualifiedRule, "color:{ }"),
                (Invalid, "var(--x)"),
                (Declaration, after),
            ],
        );
    }
}
