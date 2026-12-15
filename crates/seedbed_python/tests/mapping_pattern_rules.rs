#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{PatternRule2, Rule};
    use seedbed_python::{Expr, NodeId, NodeKind, Pattern, RuleValue, TextRange, Tree, tokenize};

    fn run(source: &str, rule: PatternRule2) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Pattern2(rule))
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn range_of(name: Option<TextRange>) -> String {
        name.map_or_else(|| "-".into(), |n| format!("{}..{}", n.start, n.end))
    }

    fn slice_of<T>(items: &[T], start: u32, len: u32) -> &[T] {
        let start = usize::try_from(start).unwrap_or(usize::MAX);
        let len = usize::try_from(len).unwrap_or(usize::MAX);
        items.get(start..start + len).unwrap_or(&[])
    }

    fn show_all(tree: &Tree, ids: &[NodeId]) -> String {
        ids.iter()
            .map(|id| show(tree, *id))
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn show(tree: &Tree, id: NodeId) -> String {
        let at = usize::try_from(id.0).unwrap_or(usize::MAX);
        let Some(node) = tree.nodes.get(at) else {
            return "?".into();
        };
        let range = format!("@{}..{}", node.range.start, node.range.end);
        match &node.kind {
            NodeKind::Pattern(Pattern::MatchMapping {
                keys,
                patterns,
                rest,
            }) => {
                let keys = slice_of(&tree.lists, keys.start, keys.len);
                let patterns = slice_of(&tree.lists, patterns.start, patterns.len);
                format!(
                    "MatchMapping{range}[{}][{}]({})",
                    show_all(tree, keys),
                    show_all(tree, patterns),
                    range_of(*rest)
                )
            }
            NodeKind::Pattern(Pattern::MatchClass {
                cls,
                patterns,
                kwd_attrs,
                kwd_patterns,
            }) => {
                let patterns = slice_of(&tree.lists, patterns.start, patterns.len);
                let kwd_patterns = slice_of(&tree.lists, kwd_patterns.start, kwd_patterns.len);
                let attrs = slice_of(&tree.identifiers, kwd_attrs.start, kwd_attrs.len)
                    .iter()
                    .map(|name| range_of(Some(*name)))
                    .collect::<Vec<_>>()
                    .join(",");
                format!(
                    "MatchClass{range}({})[{}][{attrs}][{}]",
                    show(tree, *cls),
                    show_all(tree, patterns),
                    show_all(tree, kwd_patterns)
                )
            }
            NodeKind::Pattern(Pattern::MatchSequence { .. }) => format!("MatchSequence{range}"),
            NodeKind::Pattern(Pattern::MatchAs { pattern, name }) => {
                let inner = pattern.map(|p| show(tree, p)).unwrap_or_default();
                format!("MatchAs{range}({inner} {})", range_of(*name))
            }
            NodeKind::Pattern(Pattern::MatchOr { .. }) => format!("MatchOr{range}"),
            NodeKind::Pattern(Pattern::MatchValue { .. }) => format!("MatchValue{range}"),
            NodeKind::Expr(Expr::Name { .. }) => format!("Name{range}"),
            NodeKind::Expr(Expr::Attribute { .. }) => format!("Attribute{range}"),
            NodeKind::Expr(Expr::Constant { .. }) => format!("Constant{range}"),
            NodeKind::Expr(Expr::UnaryOp { .. }) => format!("UnaryOp{range}"),
            NodeKind::Mod(..)
            | NodeKind::Stmt(..)
            | NodeKind::Expr(..)
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::Alias(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..) => format!("other{range}"),
        }
    }

    fn node(source: &str, rule: PatternRule2) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        Some((show(&tree, id), end))
    }

    fn nodes(source: &str, rule: PatternRule2) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Nodes(ids) = value else {
            return None;
        };
        Some((show_all(&tree, &ids), end))
    }

    fn pair(source: &str, rule: PatternRule2) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Pair(key, value) = value else {
            return None;
        };
        let key = key.map(|key| show(&tree, key)).unwrap_or_default();
        Some((format!("{key} {}", show(&tree, value)), end))
    }

    fn pairs(source: &str, rule: PatternRule2) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Pairs(keys, values) = value else {
            return None;
        };
        let keys = keys
            .iter()
            .map(|key| key.map(|key| show(&tree, key)).unwrap_or_default())
            .collect::<Vec<_>>()
            .join(" ");
        Some((format!("{keys} | {}", show_all(&tree, &values)), end))
    }

    #[expect(
        clippy::unnecessary_wraps,
        reason = "compared with the Option the rules return"
    )]
    fn expect(shape: &str, end: usize) -> Option<(String, usize)> {
        Some((shape.into(), end))
    }

    #[test]
    fn a_double_star_pattern_is_a_capture_target_after_two_stars() {
        assert_eq!(
            node("**rest\n", PatternRule2::DoubleStarPattern),
            expect("Name@2..6", 6)
        );
        assert_eq!(
            node("** r, 1\n", PatternRule2::DoubleStarPattern),
            expect("Name@3..4", 4)
        );
        assert_eq!(node("**_\n", PatternRule2::DoubleStarPattern), None);
        assert_eq!(node("**r.s\n", PatternRule2::DoubleStarPattern), None);
        assert_eq!(node("**r(\n", PatternRule2::DoubleStarPattern), None);
        assert_eq!(node("**r=\n", PatternRule2::DoubleStarPattern), None);
        assert_eq!(node("r\n", PatternRule2::DoubleStarPattern), None);
        assert_eq!(node("**1\n", PatternRule2::DoubleStarPattern), None);
    }

    #[test]
    fn a_key_value_pattern_is_a_literal_or_an_attribute_then_a_pattern() {
        assert_eq!(
            pair("1: x\n", PatternRule2::KeyValuePattern),
            expect("Constant@0..1 MatchAs@3..4( 3..4)", 4)
        );
        assert_eq!(
            pair("a.b: x | y, z\n", PatternRule2::KeyValuePattern),
            expect("Attribute@0..3 MatchOr@5..10", 10)
        );
        assert_eq!(
            pair("-1: 'a'\n", PatternRule2::KeyValuePattern),
            expect("UnaryOp@0..2 MatchValue@4..7", 7)
        );
        assert_eq!(pair("a: x\n", PatternRule2::KeyValuePattern), None);
        assert_eq!(pair("[1]: x\n", PatternRule2::KeyValuePattern), None);
        assert_eq!(pair("1 x\n", PatternRule2::KeyValuePattern), None);
        assert_eq!(pair("1:\n", PatternRule2::KeyValuePattern), None);
    }

    #[test]
    fn an_items_pattern_gathers_pairs_without_a_trailing_comma() {
        assert_eq!(
            pairs("1: x\n", PatternRule2::ItemsPattern),
            expect("Constant@0..1 | MatchAs@3..4( 3..4)", 4)
        );
        assert_eq!(
            pairs("1: x, a.b: y,\n", PatternRule2::ItemsPattern),
            expect(
                "Constant@0..1 Attribute@6..9 | MatchAs@3..4( 3..4) MatchAs@11..12( 11..12)",
                12
            )
        );
        assert_eq!(
            pairs("1: x, **r\n", PatternRule2::ItemsPattern),
            expect("Constant@0..1 | MatchAs@3..4( 3..4)", 4)
        );
        assert_eq!(pairs("**r\n", PatternRule2::ItemsPattern), None);
        assert_eq!(pairs(",\n", PatternRule2::ItemsPattern), None);
    }

    #[test]
    fn a_keyword_pattern_is_a_name_an_equal_sign_and_a_pattern() {
        assert_eq!(
            pair("a=x\n", PatternRule2::KeywordPattern),
            expect("Name@0..1 MatchAs@2..3( 2..3)", 3)
        );
        assert_eq!(
            pair("match = [x]\n", PatternRule2::KeywordPattern),
            expect("Name@0..5 MatchSequence@8..11", 11)
        );
        assert_eq!(pair("a x\n", PatternRule2::KeywordPattern), None);
        assert_eq!(pair("a=\n", PatternRule2::KeywordPattern), None);
        assert_eq!(pair("1=x\n", PatternRule2::KeywordPattern), None);
        assert_eq!(pair("a.b=x\n", PatternRule2::KeywordPattern), None);
    }

    #[test]
    fn keyword_patterns_and_positional_patterns_are_comma_lists() {
        assert_eq!(
            pairs("a=x, b=y,\n", PatternRule2::KeywordPatterns),
            expect(
                "Name@0..1 Name@5..6 | MatchAs@2..3( 2..3) MatchAs@7..8( 7..8)",
                8
            )
        );
        assert_eq!(
            pairs("a=x, y\n", PatternRule2::KeywordPatterns).map(|p| p.1),
            Some(3)
        );
        assert_eq!(pairs("x\n", PatternRule2::KeywordPatterns), None);
        assert_eq!(
            nodes("x, y,\n", PatternRule2::PositionalPatterns),
            expect("MatchAs@0..1( 0..1) MatchAs@3..4( 3..4)", 4)
        );
        assert_eq!(
            nodes("x, a=y\n", PatternRule2::PositionalPatterns),
            expect("MatchAs@0..1( 0..1)", 1)
        );
        assert_eq!(nodes("a=y\n", PatternRule2::PositionalPatterns), None);
        assert_eq!(nodes(",\n", PatternRule2::PositionalPatterns), None);
    }

    #[test]
    fn a_class_pattern_has_positional_then_keyword_arguments() {
        assert_eq!(
            node("C()\n", PatternRule2::ClassPattern),
            expect("MatchClass@0..3(Name@0..1)[][][]", 3)
        );
        assert_eq!(
            node("a.b.C(x,)\n", PatternRule2::ClassPattern),
            expect(
                "MatchClass@0..9(Attribute@0..5)[MatchAs@6..7( 6..7)][][]",
                9
            )
        );
        assert_eq!(
            node("C(a=x, bc=y,)\n", PatternRule2::ClassPattern),
            expect(
                "MatchClass@0..13(Name@0..1)[][2..3,7..9][MatchAs@4..5( 4..5) MatchAs@10..11( 10..11)]",
                13
            )
        );
        assert_eq!(
            node("C(x, a=y)\n", PatternRule2::ClassPattern),
            expect(
                "MatchClass@0..9(Name@0..1)[MatchAs@2..3( 2..3)][5..6][MatchAs@7..8( 7..8)]",
                9
            )
        );
        assert_eq!(node("C(a=x, y)\n", PatternRule2::ClassPattern), None);
        assert_eq!(
            node("C(a=x, a=y)\n", PatternRule2::ClassPattern).map(|c| c.1),
            Some(11)
        );
        assert_eq!(node("C(\n", PatternRule2::ClassPattern), None);
        assert_eq!(node("C(,)\n", PatternRule2::ClassPattern), None);
        assert_eq!(node("C\n", PatternRule2::ClassPattern), None);
        assert_eq!(node("1(x)\n", PatternRule2::ClassPattern), None);
    }

    #[test]
    fn a_mapping_pattern_has_items_and_an_optional_rest_last() {
        assert_eq!(
            node("{}\n", PatternRule2::MappingPattern),
            expect("MatchMapping@0..2[][](-)", 2)
        );
        assert_eq!(
            node("{**r,}\n", PatternRule2::MappingPattern),
            expect("MatchMapping@0..6[][](3..4)", 6)
        );
        assert_eq!(
            node("{1: x, **r}\n", PatternRule2::MappingPattern),
            expect(
                "MatchMapping@0..11[Constant@1..2][MatchAs@4..5( 4..5)](9..10)",
                11
            )
        );
        assert_eq!(
            node("{1: x,}\n", PatternRule2::MappingPattern),
            expect(
                "MatchMapping@0..7[Constant@1..2][MatchAs@4..5( 4..5)](-)",
                7
            )
        );
        assert_eq!(
            node("{a.b: {}, 2: [y]}\n", PatternRule2::MappingPattern),
            expect(
                "MatchMapping@0..17[Attribute@1..4 Constant@10..11][MatchMapping@6..8[][](-) MatchSequence@13..16](-)",
                17
            )
        );
        assert_eq!(node("{**r, 1: x}\n", PatternRule2::MappingPattern), None);
        assert_eq!(node("{x: 1}\n", PatternRule2::MappingPattern), None);
        assert_eq!(
            node("{1: x, **r, **s}\n", PatternRule2::MappingPattern),
            None
        );
        assert_eq!(node("{1: x\n", PatternRule2::MappingPattern), None);
        assert_eq!(node("{,}\n", PatternRule2::MappingPattern), None);
        assert_eq!(node("{1: x,,}\n", PatternRule2::MappingPattern), None);
    }

    fn refused_quickly(source: &str) {
        let started = std::time::Instant::now();
        let refused = tokenize(source.as_bytes()).is_ok_and(|tokens| {
            matches!(
                seedbed_python::parse(source.as_bytes(), &tokens),
                Err(seedbed_python::ParseError::InvalidSyntax { .. })
            )
        });
        let elapsed = started.elapsed();
        assert!(refused, "{source}");
        assert!(elapsed.as_secs() < 2, "{elapsed:?} {source}");
    }

    fn refused_at_depths(open: &str, close: &str, inner: &str) {
        for levels in [20, 40, 80, 105] {
            let depth = levels / open.len() + 1;
            let source = format!(
                "match x:\n case {}{inner}{}:\n  pass\n",
                open.repeat(depth),
                close.repeat(depth)
            );
            refused_quickly(&source);
        }
    }

    #[test]
    fn nested_mapping_and_class_patterns_with_an_innermost_failure_are_refused_in_linear_time() {
        let shapes = [
            ("{1: ", "}"),
            ("{**r, 1: ", "}"),
            ("{1: x, **r, ", "}"),
            ("C(", ")"),
            ("C(a=", ")"),
            ("C(y, a=", ")"),
            ("C(y, ", ")"),
            ("{1: C(a=", ")}"),
            ("C({1: ", "})"),
            ("{1: [C(a=(", "))]}"),
            ("C(a=[{1: (", ")}])"),
        ];
        for inner in ["x =", "x y", "1 |", "x as", "a.b.", "{**_}", "{}.", "C()="] {
            for (open, close) in shapes {
                refused_at_depths(open, close, inner);
            }
        }
    }
}
