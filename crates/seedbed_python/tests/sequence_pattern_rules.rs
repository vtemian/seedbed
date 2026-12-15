#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{PatternRule2, Rule};
    use seedbed_python::{Expr, NodeId, NodeKind, Pattern, RuleValue, Tree, tokenize};

    fn run(source: &str, rule: PatternRule2) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Pattern2(rule))
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn range_of(name: Option<seedbed_python::TextRange>) -> String {
        name.map_or_else(|| "-".into(), |n| format!("{}..{}", n.start, n.end))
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
            NodeKind::Pattern(Pattern::MatchSequence { patterns }) => {
                let start = usize::try_from(patterns.start).unwrap_or(usize::MAX);
                let len = usize::try_from(patterns.len).unwrap_or(usize::MAX);
                let items = tree.lists.get(start..start + len).unwrap_or(&[]);
                format!("MatchSequence{range}[{}]", show_all(tree, items))
            }
            NodeKind::Pattern(Pattern::MatchStar { name }) => {
                format!("MatchStar{range}({})", range_of(*name))
            }
            NodeKind::Pattern(Pattern::MatchAs { pattern, name }) => {
                let inner = pattern.map(|p| show(tree, p)).unwrap_or_default();
                format!("MatchAs{range}({inner} {})", range_of(*name))
            }
            NodeKind::Pattern(Pattern::MatchOr { .. }) => format!("MatchOr{range}"),
            NodeKind::Pattern(Pattern::MatchValue { .. }) => format!("MatchValue{range}"),
            NodeKind::Expr(Expr::Name { .. }) => format!("Name{range}"),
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

    #[expect(
        clippy::unnecessary_wraps,
        reason = "compared with the Option the rules return"
    )]
    fn pair(shape: &str, end: usize) -> Option<(String, usize)> {
        Some((shape.into(), end))
    }

    #[test]
    fn a_star_pattern_is_a_star_and_a_capture_target_or_a_wildcard() {
        assert_eq!(
            node("*ab\n", PatternRule2::StarPattern),
            pair("MatchStar@0..3(1..3)", 3)
        );
        assert_eq!(
            node("*_\n", PatternRule2::StarPattern),
            pair("MatchStar@0..2(-)", 2)
        );
        assert_eq!(
            node("* _ , x\n", PatternRule2::StarPattern),
            pair("MatchStar@0..3(-)", 3)
        );
        assert_eq!(node("*_=1\n", PatternRule2::StarPattern), None);
        assert_eq!(node("*a.b\n", PatternRule2::StarPattern), None);
        assert_eq!(node("*a(\n", PatternRule2::StarPattern), None);
        assert_eq!(node("*1\n", PatternRule2::StarPattern), None);
        assert_eq!(node("a\n", PatternRule2::StarPattern), None);
    }

    #[test]
    fn a_maybe_star_pattern_is_a_star_pattern_or_a_pattern() {
        assert_eq!(
            node("*a\n", PatternRule2::MaybeStarPattern),
            pair("MatchStar@0..2(1..2)", 2)
        );
        assert_eq!(
            node("a as b\n", PatternRule2::MaybeStarPattern),
            pair("MatchAs@0..6(MatchAs@0..1( 0..1) 5..6)", 6)
        );
        assert_eq!(
            node("a | b\n", PatternRule2::MaybeStarPattern),
            pair("MatchOr@0..5", 5)
        );
        assert_eq!(node(",\n", PatternRule2::MaybeStarPattern), None);
    }

    #[test]
    fn a_maybe_sequence_pattern_is_a_comma_list_with_an_optional_trailing_comma() {
        assert_eq!(
            nodes("a\n", PatternRule2::MaybeSequencePattern),
            pair("MatchAs@0..1( 0..1)", 1)
        );
        assert_eq!(
            nodes("a, *b\n", PatternRule2::MaybeSequencePattern),
            pair("MatchAs@0..1( 0..1) MatchStar@3..5(4..5)", 5)
        );
        assert_eq!(
            nodes("a, b,\n", PatternRule2::MaybeSequencePattern),
            pair("MatchAs@0..1( 0..1) MatchAs@3..4( 3..4)", 5)
        );
        assert_eq!(
            nodes("a,, b\n", PatternRule2::MaybeSequencePattern),
            pair("MatchAs@0..1( 0..1)", 2)
        );
        assert_eq!(nodes(",\n", PatternRule2::MaybeSequencePattern), None);
    }

    #[test]
    fn an_open_sequence_pattern_needs_a_comma() {
        assert_eq!(
            nodes("a,\n", PatternRule2::OpenSequencePattern),
            pair("MatchAs@0..1( 0..1)", 2)
        );
        assert_eq!(
            nodes("*a, b, c\n", PatternRule2::OpenSequencePattern),
            pair(
                "MatchStar@0..2(1..2) MatchAs@4..5( 4..5) MatchAs@7..8( 7..8)",
                8
            )
        );
        assert_eq!(nodes("a\n", PatternRule2::OpenSequencePattern), None);
        assert_eq!(nodes("*a\n", PatternRule2::OpenSequencePattern), None);
        assert_eq!(nodes(",a\n", PatternRule2::OpenSequencePattern), None);
    }

    #[test]
    fn a_sequence_pattern_is_brackets_or_parentheses_around_items() {
        assert_eq!(
            node("[]\n", PatternRule2::SequencePattern),
            pair("MatchSequence@0..2[]", 2)
        );
        assert_eq!(
            node("()\n", PatternRule2::SequencePattern),
            pair("MatchSequence@0..2[]", 2)
        );
        assert_eq!(
            node("[a,]\n", PatternRule2::SequencePattern),
            pair("MatchSequence@0..4[MatchAs@1..2( 1..2)]", 4)
        );
        assert_eq!(
            node("(a, *_)\n", PatternRule2::SequencePattern),
            pair(
                "MatchSequence@0..7[MatchAs@1..2( 1..2) MatchStar@4..6(-)]",
                7
            )
        );
        assert_eq!(
            node("[[a], ()]\n", PatternRule2::SequencePattern),
            pair(
                "MatchSequence@0..9[MatchSequence@1..4[MatchAs@2..3( 2..3)] MatchSequence@6..8[]]",
                9
            )
        );
        assert_eq!(node("(a)\n", PatternRule2::SequencePattern), None);
        assert_eq!(node("(*a)\n", PatternRule2::SequencePattern), None);
        assert_eq!(node("[a b]\n", PatternRule2::SequencePattern), None);
        assert_eq!(node("[a\n", PatternRule2::SequencePattern), None);
        assert_eq!(node("(a,\n", PatternRule2::SequencePattern), None);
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
        for depth in [20, 40, 80, 105] {
            let levels = depth / open.len() + 1;
            let source = format!(
                "match x:\n case {}{inner}{}:\n  pass\n",
                open.repeat(levels),
                close.repeat(levels)
            );
            refused_quickly(&source);
        }
    }

    #[test]
    fn nested_sequence_patterns_with_an_innermost_failure_are_refused_in_linear_time() {
        let shapes = [
            ("[", "]"),
            ("(", ",)"),
            ("[(", ",)]"),
            ("([", "],)"),
            ("[*a, ", "]"),
        ];
        for inner in ["x =", "x y", "*a.b", "1 |", "x as", "a.b."] {
            for (open, close) in shapes {
                refused_at_depths(open, close, inner);
            }
        }
    }
}
