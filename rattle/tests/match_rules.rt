#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{PatternRule1, Rule};
    use seedbed_python::{
        Expr, NodeId, NodeKind, ParseError, Pattern, RuleMatch, RuleValue, Stmt, Tree, parse,
        tokenize,
    };

    fn parsed(source: &str) -> Option<Tree> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        parse(source.as_bytes(), &tokens).ok()
    }

    fn run(source: &str, rule: PatternRule1) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Pattern1(rule))
            .ok()
            .flatten()
    }

    fn root(found: &RuleMatch) -> Option<NodeId> {
        if let RuleValue::Node(id) = found.value {
            Some(id)
        } else {
            None
        }
    }

    fn kind(tree: &Tree, id: NodeId) -> Option<&NodeKind> {
        let at = usize::try_from(id.0).ok()?;
        tree.nodes.get(at).map(|node| &node.kind)
    }

    fn range(tree: &Tree, id: NodeId) -> Option<(usize, usize)> {
        let at = usize::try_from(id.0).ok()?;
        tree.nodes
            .get(at)
            .map(|node| (node.range.start, node.range.end))
    }

    fn list(tree: &Tree, start: u32, len: u32) -> Vec<NodeId> {
        let from = usize::try_from(start).unwrap_or(usize::MAX);
        let to = from + usize::try_from(len).unwrap_or(usize::MAX);
        tree.lists
            .get(from..to)
            .map(<[NodeId]>::to_vec)
            .unwrap_or_default()
    }

    #[test]
    fn a_match_statement_ends_at_its_last_solid_token() {
        let source = "match x:\n    case 1:\n        pass\n    case 2:\n        pass\nz = 1\n";
        let found = run(source, PatternRule1::MatchStmt).unwrap();
        let id = root(&found).unwrap();
        assert_eq!(range(&found.tree, id), Some((0, 58)));
        let Some(NodeKind::Stmt(Stmt::Match { subject, cases })) = kind(&found.tree, id) else {
            panic!("not a match statement");
        };
        assert_eq!(range(&found.tree, *subject), Some((6, 7)));
        let items = list(&found.tree, cases.start, cases.len);
        assert_eq!(items.len(), 2);
        assert_eq!(range(&found.tree, items[0]), Some((13, 33)));
        assert_eq!(range(&found.tree, items[1]), Some((38, 58)));
        assert!(matches!(
            kind(&found.tree, items[0]),
            Some(NodeKind::MatchCase(_))
        ));
    }

    #[test]
    fn a_subject_with_a_comma_is_a_tuple() {
        for (source, expected) in [("x, y:", (0, 4)), ("x,:", (0, 2)), ("*a, b:", (0, 5))] {
            let found = run(source, PatternRule1::SubjectExpr).unwrap();
            let id = root(&found).unwrap();
            assert!(matches!(
                kind(&found.tree, id),
                Some(NodeKind::Expr(Expr::Tuple { .. }))
            ));
            assert_eq!(range(&found.tree, id), Some(expected), "{source}");
        }
        let found = run("x := 1:", PatternRule1::SubjectExpr).unwrap();
        assert!(matches!(
            kind(&found.tree, root(&found).unwrap()),
            Some(NodeKind::Expr(Expr::NamedExpr { .. }))
        ));
        assert!(run("*a:", PatternRule1::SubjectExpr).is_none());
    }

    #[test]
    fn a_guard_is_the_expression_after_if() {
        let found = run("if a and b:", PatternRule1::Guard).unwrap();
        let id = root(&found).unwrap();
        assert_eq!(range(&found.tree, id), Some((3, 10)));
        assert!(run("a", PatternRule1::Guard).is_none());
        assert!(run("if:", PatternRule1::Guard).is_none());
    }

    #[test]
    fn a_case_block_holds_pattern_guard_and_body() {
        let found = run("case 1 if y:\n    pass\n", PatternRule1::CaseBlock).unwrap();
        let id = root(&found).unwrap();
        let Some(NodeKind::MatchCase(case)) = kind(&found.tree, id) else {
            panic!("not a case");
        };
        assert!(case.guard.is_some());
        assert_eq!(list(&found.tree, case.body.start, case.body.len).len(), 1);
        assert_eq!(range(&found.tree, id), Some((0, 21)));
        let found = run("case 1: pass\n", PatternRule1::CaseBlock).unwrap();
        let Some(NodeKind::MatchCase(case)) = kind(&found.tree, root(&found).unwrap()) else {
            panic!("not a case");
        };
        assert!(case.guard.is_none());
        assert!(run("case 1\n", PatternRule1::CaseBlock).is_none());
    }

    #[test]
    fn an_or_pattern_of_one_item_is_that_item() {
        let found = run("1 | 2 | 3", PatternRule1::OrPattern).unwrap();
        let id = root(&found).unwrap();
        let Some(NodeKind::Pattern(Pattern::MatchOr { patterns })) = kind(&found.tree, id) else {
            panic!("not an or pattern");
        };
        assert_eq!(patterns.len, 3);
        assert_eq!(range(&found.tree, id), Some((0, 9)));
        let found = run("1", PatternRule1::OrPattern).unwrap();
        assert!(matches!(
            kind(&found.tree, root(&found).unwrap()),
            Some(NodeKind::Pattern(Pattern::MatchValue { .. }))
        ));
        assert!(run("1 |", PatternRule1::OrPattern).is_some());
        assert_eq!(run("1 |", PatternRule1::OrPattern).unwrap().end, 1);
    }

    #[test]
    fn patterns_reach_the_or_pattern() {
        for rule in [
            PatternRule1::Patterns,
            PatternRule1::Pattern,
            PatternRule1::ClosedPattern,
        ] {
            let found = run("1 | 2", rule);
            assert!(found.is_some());
        }
        assert_eq!(run("1 as x", PatternRule1::AsPattern).unwrap().end, 6);
        assert_eq!(run("1 as x", PatternRule1::Pattern).unwrap().end, 6);
        assert_eq!(run("1 as 2", PatternRule1::Pattern).unwrap().end, 1);
        assert_eq!(run("1, 2", PatternRule1::Patterns).unwrap().end, 4);
    }

    #[test]
    fn match_and_case_stay_ordinary_names() {
        for source in [
            "match = 1\n",
            "match.x = 2\n",
            "match[0] = 3\n",
            "match(1)\n",
            "match: int = 1\n",
            "match * 2\n",
            "match -1\n",
            "match, x = 1, 2\n",
            "case = 1\ncase(2)\n",
            "match (x), y\n",
        ] {
            let tree = parsed(source).unwrap();
            let has_match = tree
                .nodes
                .iter()
                .any(|node| matches!(node.kind, NodeKind::Stmt(Stmt::Match { .. })));
            assert!(!has_match, "{source}");
        }
        let source = "match (x), y:\n case 1:\n  pass\n";
        let tree = parsed(source).unwrap();
        assert!(
            tree.nodes
                .iter()
                .any(|node| matches!(node.kind, NodeKind::Stmt(Stmt::Match { .. })))
        );
    }

    fn refused_quickly(source: &str) {
        let started = std::time::Instant::now();
        let refused = tokenize(source.as_bytes()).is_ok_and(|tokens| {
            matches!(
                seedbed_python::parse(source.as_bytes(), &tokens),
                Err(ParseError::InvalidSyntax { .. })
            )
        });
        let elapsed = started.elapsed();
        assert!(refused, "{source}");
        assert!(elapsed.as_secs() < 2, "{elapsed:?} {source}");
    }

    fn nested_matches(depth: usize, case: &str, innermost: &str) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let pad = " ".repeat(level * 2);
            source = format!("{source}{pad}match x:\n{pad} {case}\n");
        }
        source.push_str(&" ".repeat(depth * 2));
        source.push_str(innermost);
        source.push('\n');
        source
    }

    #[test]
    fn nested_failing_match_statements_are_refused_in_linear_time() {
        for case in ["case 1:", "case 1 | 2:", "case 1 if y:", "case 1 as z:"] {
            refused_quickly(&nested_matches(40, case, "x = ="));
            refused_quickly(&nested_matches(49, case, "x = ="));
        }
        refused_quickly(&nested_matches(40, "case 1:", "case 2:"));
    }

    #[test]
    fn a_match_that_is_a_call_is_refused_in_linear_time() {
        let mut inner = "x".to_owned();
        for _ in 0..37 {
            inner = format!("f({inner})");
        }
        refused_quickly(&format!("match({inner}) =\n"));
        let mut inner = "x".to_owned();
        for _ in 0..36 {
            inner = format!("({inner})");
        }
        refused_quickly(&format!("match({inner}) +\n"));
        refused_quickly(&format!("match ({inner}), {inner}, {inner}:\n"));
    }

    #[test]
    fn long_or_chains_are_parsed_once_per_position() {
        let chain = vec!["1"; 20000].join(" | ");
        refused_quickly(&format!("match x:\n case {chain} as 1:\n  pass\n"));
        refused_quickly(&format!("match x:\n case {chain} if:\n  pass\n"));
        refused_quickly(&format!("match x:\n case {chain}:\n  x = =\n"));
        let cases = "case 1:\n  pass\n ".repeat(5000);
        refused_quickly(&format!("match x:\n {cases}case 1:\n  x = =\n"));
    }

    #[test]
    fn deep_subjects_and_many_cases_are_accepted() {
        let source = format!("match x:\n {}", "case 1:\n  pass\n ".repeat(3000));
        assert!(parsed(&source).is_some());
    }
}
