#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{CompoundRule, Rule};
    use seedbed_python::{
        ExceptHandler, Expr, NodeId, NodeKind, ParseError, RuleMatch, RuleValue, Stmt, Tree,
        WithItem, tokenize,
    };

    fn run(source: &str, rule: CompoundRule) -> Result<Option<RuleMatch>, ParseError> {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return Ok(None);
        };
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Compound(rule))
    }

    fn found(source: &str, rule: CompoundRule) -> Option<RuleMatch> {
        run(source, rule).ok().flatten()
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

    fn node_of(found: &RuleMatch) -> Option<NodeId> {
        let RuleValue::Node(id) = found.value else {
            return None;
        };
        Some(id)
    }

    fn node_kind(found: &RuleMatch) -> Option<&NodeKind> {
        kind(&found.tree, node_of(found)?)
    }

    fn node_range(found: &RuleMatch) -> Option<(usize, usize)> {
        range(&found.tree, node_of(found)?)
    }

    fn at_end(source: &str, needle: &str) -> usize {
        source.find(needle).map_or(0, |at| at + needle.len())
    }

    #[test]
    fn for_ends_at_the_last_statement_of_its_else_block() {
        let source = "for x in y:\n    a\nelse:\n    b\nc\n";
        let found = found(source, CompoundRule::ForStmt);
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(node_range(&found), Some((0, at_end(source, "    b"))));
        assert_eq!(found.end, at_end(source, "    b\n"));
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::Stmt(Stmt::For { body, orelse, .. })) if body.len == 1 && orelse.len == 1
        ));
    }

    #[test]
    fn async_for_has_its_own_node_and_starts_at_async() {
        let source = "async for x in y:\n    pass\n";
        let found = found(source, CompoundRule::ForStmt);
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(node_range(&found), Some((0, at_end(source, "pass"))));
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::Stmt(Stmt::AsyncFor { .. }))
        ));
    }

    #[test]
    fn for_over_a_tuple_target_and_a_starred_iterable() {
        let found = found("for a, (b, c) in *d, e: pass\n", CompoundRule::ForStmt);
        assert!(matches!(
            found.as_ref().and_then(node_kind),
            Some(NodeKind::Stmt(Stmt::For { .. }))
        ));
    }

    #[test]
    fn for_after_the_cut_never_matches_instead_of_backtracking() {
        assert!(matches!(
            run("for x in :\n    pass\n", CompoundRule::ForStmt),
            Ok(None)
        ));
        assert!(matches!(
            run("for x in y:\npass\n", CompoundRule::ForStmt),
            Ok(None)
        ));
        assert!(matches!(
            run("for x in y\n    pass\n", CompoundRule::ForStmt),
            Ok(None)
        ));
        assert!(matches!(
            run("while x:\n    pass\n", CompoundRule::ForStmt),
            Ok(None)
        ));
        assert!(matches!(
            run("async x in y:\n    pass\n", CompoundRule::ForStmt),
            Ok(None)
        ));
    }

    #[test]
    fn with_item_with_and_without_a_target() {
        let source = "a as b, c";
        let found = found(source, CompoundRule::WithItem);
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(node_range(&found), Some((0, 6)));
        assert_eq!(found.end, 6);
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::WithItem(WithItem {
                optional_vars: Some(_),
                ..
            }))
        ));
        let found = found_plain("a, c");
        assert_eq!(found, Some((0, 1)));
    }

    fn found_plain(source: &str) -> Option<(usize, usize)> {
        let found = found(source, CompoundRule::WithItem)?;
        node_range(&found)
    }

    #[test]
    fn with_item_target_needs_a_following_comma_paren_or_colon() {
        assert_eq!(found_plain("a as b c"), Some((0, 1)));
        assert_eq!(found_plain("a as b + c"), Some((0, 1)));
        assert_eq!(found_plain("a as b:"), Some((0, 6)));
        assert_eq!(found_plain("a as b"), Some((0, 1)));
        assert!(matches!(run("", CompoundRule::WithItem), Ok(None)));
    }

    #[test]
    fn with_forms_and_item_counts() {
        let cases = [
            ("with a: pass\n", 1, false),
            ("with a, b as c: pass\n", 2, false),
            ("with (a, b): pass\n", 2, false),
            ("with (a, b,): pass\n", 2, false),
            ("with (a, b) as c: pass\n", 1, false),
            ("with (a): pass\n", 1, false),
            ("with (a as b, c as d): pass\n", 2, false),
            ("with (a, b), c: pass\n", 2, false),
            ("async with (a, b): pass\n", 2, true),
            ("async with a as b: pass\n", 1, true),
        ];
        for (source, count, is_async) in cases {
            let found = found(source, CompoundRule::WithStmt);
            let Some(found) = found else {
                panic!("no match: {source}");
            };
            assert_eq!(node_range(&found), Some((0, at_end(source, "pass"))));
            let items = match node_kind(&found) {
                Some(NodeKind::Stmt(Stmt::With { items, .. })) if !is_async => items.len,
                Some(NodeKind::Stmt(Stmt::AsyncWith { items, .. })) if is_async => items.len,
                _ => panic!("wrong kind: {source}"),
            };
            assert_eq!(items, count, "{source}");
        }
    }

    #[test]
    fn with_parenthesised_head_falls_back_to_one_tuple_expression() {
        let found = found("with (a, b) as c: pass\n", CompoundRule::WithStmt);
        let Some(found) = found else {
            panic!("no match");
        };
        let Some(NodeKind::Stmt(Stmt::With { items, .. })) = node_kind(&found) else {
            panic!("not a with");
        };
        let first = usize::try_from(items.start)
            .ok()
            .and_then(|at| found.tree.lists.get(at).copied());
        let Some(NodeKind::WithItem(WithItem {
            context_expr,
            optional_vars: Some(_),
        })) = first.and_then(|id| kind(&found.tree, id))
        else {
            panic!("not an item with a target");
        };
        assert!(matches!(
            kind(&found.tree, *context_expr),
            Some(NodeKind::Expr(Expr::Tuple { .. }))
        ));
    }

    #[test]
    fn with_refusals() {
        for source in [
            "with: pass\n",
            "with a\n    pass\n",
            "with (a, b: pass\n",
            "with a as: pass\n",
            "with a, : pass\n",
            "with (a, b):\npass\n",
            "async: pass\n",
        ] {
            assert!(
                matches!(run(source, CompoundRule::WithStmt), Ok(None)),
                "{source}"
            );
        }
    }

    #[test]
    fn deeply_failing_parenthesised_with_stays_linear() {
        let mut source = String::new();
        for level in 0..90 {
            source = format!("{source}{}with (a):\n", " ".repeat(level));
        }
        source = format!("{source}{}x = = 1\n", " ".repeat(90));
        assert!(!matches!(run(&source, CompoundRule::WithStmt), Ok(Some(_))));
    }

    fn try_shape(found: &RuleMatch) -> Option<(bool, u32, u32, u32)> {
        match node_kind(found)? {
            NodeKind::Stmt(Stmt::Try {
                handlers,
                orelse,
                finalbody,
                ..
            }) => Some((false, handlers.len, orelse.len, finalbody.len)),
            NodeKind::Stmt(Stmt::TryStar {
                handlers,
                orelse,
                finalbody,
                ..
            }) => Some((true, handlers.len, orelse.len, finalbody.len)),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => None,
        }
    }

    #[test]
    fn try_picks_the_alternative_in_grammar_order() {
        let cases = [
            ("try: a\nfinally: b\n", (false, 0, 0, 1)),
            ("try: a\nexcept: b\n", (false, 1, 0, 0)),
            (
                "try: a\nexcept A: b\nexcept B: c\nelse: d\nfinally: e\n",
                (false, 2, 1, 1),
            ),
            ("try: a\nexcept* A: b\nelse: d\n", (true, 1, 1, 0)),
            (
                "try: a\nexcept* A: b\nexcept* B: b\nfinally: e\n",
                (true, 2, 0, 1),
            ),
            (
                "try: a\nexcept A: b\nelse: c\nfinally: d; e\n",
                (false, 1, 1, 2),
            ),
        ];
        for (source, shape) in cases {
            let found = found(source, CompoundRule::TryStmt);
            let Some(found) = found else {
                panic!("no match: {source}");
            };
            assert_eq!(try_shape(&found), Some(shape), "{source}");
            assert_eq!(found.end, source.len(), "{source}");
            assert_eq!(node_range(&found), Some((0, source.len() - 1)), "{source}");
        }
    }

    #[test]
    fn try_stops_before_a_handler_of_the_other_kind() {
        let source = "try: a\nexcept A: b\nexcept* B: c\n";
        let found = found(source, CompoundRule::TryStmt);
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(try_shape(&found), Some((false, 1, 0, 0)));
        assert_eq!(found.end, at_end(source, "except A: b\n"));
        let source = "try: a\nexcept* A: b\nexcept B: c\n";
        let found = found_try(source);
        assert_eq!(found, Some((true, 1, 0, 0)));
    }

    fn found_try(source: &str) -> Option<(bool, u32, u32, u32)> {
        let found = found(source, CompoundRule::TryStmt)?;
        try_shape(&found)
    }

    #[test]
    fn try_without_handlers_or_finally_does_not_match() {
        assert!(matches!(run("try: a\n", CompoundRule::TryStmt), Ok(None)));
        assert!(matches!(
            run("try: a\nelse: b\n", CompoundRule::TryStmt),
            Ok(None)
        ));
        assert!(matches!(
            run("try: a\nfinally: b\nexcept A: c\n", CompoundRule::TryStmt)
                .map(|found| found.map(|found| found.end)),
            Ok(Some(_))
        ));
        assert!(matches!(
            run("try:\npass\nfinally: b\n", CompoundRule::TryStmt),
            Ok(None)
        ));
    }

    #[test]
    fn try_colon_is_forced() {
        assert!(matches!(
            run("try pass\n", CompoundRule::TryStmt),
            Err(ParseError::InvalidSyntax { offset: 4 })
        ));
        assert!(matches!(
            run("try\n", CompoundRule::TryStmt),
            Err(ParseError::InvalidSyntax { .. })
        ));
        assert!(matches!(
            run("try: a\nfinally b\n", CompoundRule::TryStmt),
            Err(ParseError::InvalidSyntax { offset: 15 })
        ));
        assert!(matches!(
            run("try: a\nexcept A: b\nelse c\n", CompoundRule::TryStmt),
            Err(ParseError::InvalidSyntax { offset: 24 })
        ));
    }

    fn handler_parts(found: &RuleMatch) -> Option<(bool, bool, u32)> {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
            type_, name, body, ..
        }) = node_kind(found)?
        else {
            return None;
        };
        Some((type_.is_some(), name.is_some(), body.len))
    }

    #[test]
    fn except_block_forms() {
        let cases = [
            ("except: a\n", (false, false, 1)),
            ("except A: a; b\n", (true, false, 2)),
            ("except A as b:\n    a\n    c\n", (true, true, 2)),
            ("except A, B: a\n", (true, false, 1)),
            ("except A, B,: a\n", (true, false, 1)),
            ("except (A, B): a\n", (true, false, 1)),
        ];
        for (source, parts) in cases {
            let found = found(source, CompoundRule::ExceptBlock);
            let Some(found) = found else {
                panic!("no match: {source}");
            };
            assert_eq!(handler_parts(&found), Some(parts), "{source}");
            assert_eq!(found.end, source.len(), "{source}");
            assert_eq!(
                node_range(&found),
                Some((0, source.trim_end().len())),
                "{source}"
            );
        }
    }

    #[test]
    fn except_expressions_without_parentheses_make_a_tuple() {
        let found = found("except A, B: a\n", CompoundRule::ExceptBlock);
        let Some(found) = found else {
            panic!("no match");
        };
        let Some(NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
            type_: Some(type_), ..
        })) = node_kind(&found)
        else {
            panic!("no type");
        };
        assert!(matches!(
            kind(&found.tree, *type_),
            Some(NodeKind::Expr(Expr::Tuple { .. }))
        ));
    }

    #[test]
    fn except_block_refusals() {
        for source in [
            "except A as 1: a\n",
            "except A as b.c: a\n",
            "except A, B as c: a\n",
            "except A B: a\n",
            "except A\n    a\n",
            "except *A: a\n",
            "except:\na\n",
            "finally: a\n",
        ] {
            assert!(
                matches!(run(source, CompoundRule::ExceptBlock), Ok(None)),
                "{source}"
            );
        }
    }

    #[test]
    fn except_star_block_forms() {
        let cases = [
            ("except* A: a\n", (true, false, 1)),
            ("except *A as b: a; c\n", (true, true, 2)),
            ("except* A, B: a\n", (true, false, 1)),
            ("except* (A, B) as c:\n    a\n", (true, true, 1)),
        ];
        for (source, parts) in cases {
            let found = found(source, CompoundRule::ExceptStarBlock);
            let Some(found) = found else {
                panic!("no match: {source}");
            };
            assert_eq!(handler_parts(&found), Some(parts), "{source}");
            assert_eq!(found.end, source.len(), "{source}");
        }
    }

    #[test]
    fn except_star_block_refusals() {
        for source in [
            "except*: a\n",
            "except: a\n",
            "except A: a\n",
            "except* A as 1: a\n",
            "except* A, B as c: a\n",
            "except* A\n    a\n",
            "except** A: a\n",
        ] {
            assert!(
                matches!(run(source, CompoundRule::ExceptStarBlock), Ok(None)),
                "{source}"
            );
        }
    }

    #[test]
    fn finally_block_returns_the_statements_of_its_block() {
        let found = found("finally:\n    a\n    b\n", CompoundRule::FinallyBlock);
        assert!(matches!(
            found.as_ref().map(|found| &found.value),
            Some(RuleValue::Nodes(nodes)) if nodes.len() == 2
        ));
        let found = found_nodes("finally: a; b; c\n");
        assert_eq!(found, Some(3));
        assert!(matches!(
            run("else: a\n", CompoundRule::FinallyBlock),
            Ok(None)
        ));
        assert!(matches!(
            run("finally:\na\n", CompoundRule::FinallyBlock),
            Ok(None)
        ));
    }

    fn found_nodes(source: &str) -> Option<usize> {
        let found = found(source, CompoundRule::FinallyBlock)?;
        let RuleValue::Nodes(nodes) = found.value else {
            return None;
        };
        Some(nodes.len())
    }

    #[test]
    fn finally_colon_is_forced() {
        assert!(matches!(
            run("finally a\n", CompoundRule::FinallyBlock),
            Err(ParseError::InvalidSyntax { offset: 8 })
        ));
    }
    fn nested_handlers(handler: &str, depth: usize) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let indent = " ".repeat(level);
            source.push_str(
                &[
                    &indent, "try:\n", &indent, " pass\n", &indent, handler, "\n",
                ]
                .concat(),
            );
        }
        source.push_str(&" ".repeat(depth));
        source.push_str("x = =\n");
        source
    }

    fn nested_headers(header: &str, depth: usize) -> String {
        let mut source = String::new();
        for level in 0..depth {
            source.push_str(&" ".repeat(level));
            source.push_str(header);
            source.push('\n');
        }
        source.push_str(&" ".repeat(depth));
        source.push_str("x = =\n");
        source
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

    #[test]
    fn nested_except_handlers_are_refused_in_linear_time() {
        for handler in [
            "except A:",
            "except A as e:",
            "except A, B:",
            "except (A, B):",
            "except* A:",
            "except* A as e:",
            "except* A, B:",
            "except:",
            "finally:",
        ] {
            refused_quickly(&nested_handlers(handler, 40));
        }
    }

    #[test]
    fn nested_compound_statements_are_refused_in_linear_time() {
        for header in [
            "for x in y:",
            "async for x in y:",
            "while x:",
            "if x:",
            "with a:",
            "with (a):",
            "with (a, b):",
            "with (a as b):",
            "with (a), (b):",
            "async with (a):",
            "try:",
        ] {
            refused_quickly(&nested_headers(header, 40));
        }
    }
}
