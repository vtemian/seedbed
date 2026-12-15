#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{PatternRule1, PatternRule2, Rule};
    use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Pattern, RuleValue, Tree, tokenize};

    fn run(source: &str, rule: Rule) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn context_name(ctx: ExprContext) -> &'static str {
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
            ExprContext::Del => "Del",
        }
    }

    fn show(tree: &Tree, id: NodeId) -> String {
        let at = usize::try_from(id.0).unwrap_or(usize::MAX);
        let Some(node) = tree.nodes.get(at) else {
            return "?".into();
        };
        let range = format!("@{}..{}", node.range.start, node.range.end);
        match &node.kind {
            NodeKind::Pattern(Pattern::MatchAs { pattern, name }) => {
                let inner = pattern.map(|p| show(tree, p)).unwrap_or_default();
                let name = name.map_or_else(|| "-".into(), |n| format!("{}..{}", n.start, n.end));
                format!("MatchAs{range}({inner} {name})")
            }
            NodeKind::Pattern(Pattern::MatchValue { value }) => {
                format!("MatchValue{range}({})", show(tree, *value))
            }
            NodeKind::Expr(Expr::Name { ctx, .. }) => {
                format!("Name{range}({})", context_name(*ctx))
            }
            NodeKind::Expr(Expr::Attribute { value, attr, ctx }) => format!(
                "Attribute{range}({} {}..{} {})",
                show(tree, *value),
                attr.start,
                attr.end,
                context_name(*ctx)
            ),
            NodeKind::Expr(Expr::Constant { .. }) => format!("Constant{range}"),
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

    fn one(source: &str, rule: Rule) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        Some((show(&tree, id), end))
    }

    fn first(source: &str, rule: PatternRule1) -> Option<(String, usize)> {
        one(source, Rule::Pattern1(rule))
    }

    fn second(source: &str, rule: PatternRule2) -> Option<(String, usize)> {
        one(source, Rule::Pattern2(rule))
    }

    #[expect(
        clippy::unnecessary_wraps,
        reason = "compared with the Option the rules return"
    )]
    fn pair(shape: &str, end: usize) -> Option<(String, usize)> {
        Some((shape.into(), end))
    }

    #[test]
    fn a_capture_target_is_a_name_in_store_context() {
        assert_eq!(
            first("xy\n", PatternRule1::PatternCaptureTarget),
            pair("Name@0..2(Store)", 2)
        );
        assert_eq!(first("_\n", PatternRule1::PatternCaptureTarget), None);
        assert_eq!(first("x.y\n", PatternRule1::PatternCaptureTarget), None);
        assert_eq!(first("x(1)\n", PatternRule1::PatternCaptureTarget), None);
        assert_eq!(first("x=1\n", PatternRule1::PatternCaptureTarget), None);
        assert_eq!(
            first("_x\n", PatternRule1::PatternCaptureTarget),
            pair("Name@0..2(Store)", 2)
        );
        assert_eq!(first("1\n", PatternRule1::PatternCaptureTarget), None);
    }

    #[test]
    fn a_capture_pattern_binds_the_name() {
        assert_eq!(
            first("abc\n", PatternRule1::CapturePattern),
            pair("MatchAs@0..3( 0..3)", 3)
        );
        assert_eq!(first("_\n", PatternRule1::CapturePattern), None);
        assert_eq!(first("a.b\n", PatternRule1::CapturePattern), None);
    }

    #[test]
    fn a_wildcard_is_an_underscore_not_followed_by_equals() {
        assert_eq!(
            second("_\n", PatternRule2::WildcardPattern),
            pair("MatchAs@0..1( -)", 1)
        );
        assert_eq!(second("_=1\n", PatternRule2::WildcardPattern), None);
        assert_eq!(second("__\n", PatternRule2::WildcardPattern), None);
        assert_eq!(
            second("_.b\n", PatternRule2::WildcardPattern),
            pair("MatchAs@0..1( -)", 1)
        );
    }

    #[test]
    fn an_attr_is_a_chain_of_loaded_attributes() {
        assert_eq!(
            second("a.b\n", PatternRule2::Attr),
            pair("Attribute@0..3(Name@0..1(Load) 2..3 Load)", 3)
        );
        assert_eq!(
            second("a.b.c\n", PatternRule2::Attr),
            pair(
                "Attribute@0..5(Attribute@0..3(Name@0..1(Load) 2..3 Load) 4..5 Load)",
                5
            )
        );
        assert_eq!(second("a\n", PatternRule2::Attr), None);
        assert_eq!(second("a.\n", PatternRule2::Attr), None);
        assert_eq!(second("a.1\n", PatternRule2::Attr), None);
        assert_eq!(
            second("a.b(1)\n", PatternRule2::Attr),
            pair("Attribute@0..3(Name@0..1(Load) 2..3 Load)", 3)
        );
    }

    #[test]
    fn a_name_or_attr_is_the_longest_attr_or_a_name() {
        assert_eq!(
            second("a\n", PatternRule2::NameOrAttr),
            pair("Name@0..1(Load)", 1)
        );
        assert_eq!(
            second("a.b.c\n", PatternRule2::NameOrAttr),
            pair(
                "Attribute@0..5(Attribute@0..3(Name@0..1(Load) 2..3 Load) 4..5 Load)",
                5
            )
        );
        assert_eq!(second(".a\n", PatternRule2::NameOrAttr), None);
    }

    #[test]
    fn a_value_pattern_stops_before_a_dot_a_paren_or_an_equals() {
        assert_eq!(
            second("a.b\n", PatternRule2::ValuePattern),
            pair(
                "MatchValue@0..3(Attribute@0..3(Name@0..1(Load) 2..3 Load))",
                3
            )
        );
        assert_eq!(second("a\n", PatternRule2::ValuePattern), None);
        assert_eq!(second("a.b(\n", PatternRule2::ValuePattern), None);
        assert_eq!(second("a.b=1\n", PatternRule2::ValuePattern), None);
        assert_eq!(second("a.b.\n", PatternRule2::ValuePattern), None);
    }

    #[test]
    fn a_group_pattern_is_its_inner_pattern_without_the_parentheses() {
        assert_eq!(
            second("(1)\n", PatternRule2::GroupPattern),
            pair("MatchValue@1..2(Constant@1..2)", 3)
        );
        assert_eq!(
            second("( ( x ) )\n", PatternRule2::GroupPattern),
            pair("MatchAs@4..5( 4..5)", 9)
        );
        assert_eq!(
            second("(a.b)\n", PatternRule2::GroupPattern),
            pair(
                "MatchValue@1..4(Attribute@1..4(Name@1..2(Load) 3..4 Load))",
                5
            )
        );
        assert_eq!(second("(1\n", PatternRule2::GroupPattern), None);
        assert_eq!(second("()\n", PatternRule2::GroupPattern), None);
        assert_eq!(second("1\n", PatternRule2::GroupPattern), None);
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

    #[test]
    fn nested_group_patterns_with_an_innermost_failure_are_refused_in_linear_time() {
        for depth in [40, 100, 157] {
            for inner in ["x =", "x.", "1 |", "x as", "a.b.", "_ ="] {
                let source = format!(
                    "match x:\n case {}{inner}{}:\n  pass\n",
                    "(".repeat(depth),
                    ")".repeat(depth)
                );
                refused_quickly(&source);
            }
        }
    }

    #[test]
    fn long_attribute_chains_are_parsed_once_per_position() {
        let chain = vec!["a"; 5000].join(".");
        let source = format!("match x:\n case {chain}:\n  pass\n");
        let tokens = tokenize(source.as_bytes()).ok();
        assert!(tokens.is_some_and(|t| seedbed_python::parse(source.as_bytes(), &t).is_ok()));
        refused_quickly(&format!("match x:\n case {chain}.:\n  pass\n"));
        refused_quickly(&format!("match x:\n case {chain} =:\n  pass\n"));
    }
}
