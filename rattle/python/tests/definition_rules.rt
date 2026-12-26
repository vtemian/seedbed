#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{DefinitionRule, Rule};
    use seedbed_python::{
        NodeId, NodeKind, ParseError, RuleMatch, RuleValue, Stmt, Tree, tokenize,
    };

    fn run(source: &str, rule: DefinitionRule) -> Result<Option<RuleMatch>, ParseError> {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return Ok(None);
        };
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Definition(rule))
    }

    fn found(source: &str, rule: DefinitionRule) -> Option<RuleMatch> {
        run(source, rule).ok().flatten()
    }

    fn node_of(found: &RuleMatch) -> Option<(&NodeKind, (usize, usize))> {
        let RuleValue::Node(id) = found.value else {
            return None;
        };
        let at = usize::try_from(id.0).ok()?;
        let node = found.tree.nodes.get(at)?;
        Some((&node.kind, (node.range.start, node.range.end)))
    }

    fn arguments_empty(tree: &Tree, id: NodeId) -> bool {
        let node = usize::try_from(id.0).ok().and_then(|at| tree.nodes.get(at));
        matches!(
            node.map(|node| &node.kind),
            Some(NodeKind::Arguments(arguments))
                if arguments.args.len == 0 && arguments.posonlyargs.len == 0
                    && arguments.kwonlyargs.len == 0 && arguments.vararg.is_none()
                    && arguments.kwarg.is_none()
        )
    }

    #[test]
    fn decorated_function_starts_at_def_and_keeps_its_decorators() {
        let source = "@a\n@b\ndef f():\n    pass\n";
        let Some(found) = found(source, DefinitionRule::FunctionDef) else {
            panic!("no match");
        };
        let Some((
            NodeKind::Stmt(Stmt::FunctionDef {
                decorator_list,
                args,
                ..
            }),
            range,
        )) = node_of(&found)
        else {
            panic!("not a function");
        };
        assert_eq!(decorator_list.len, 2);
        assert_eq!(range, (6, source.len() - 1));
        assert!(arguments_empty(&found.tree, *args));
        assert_eq!(found.end, source.len());
    }

    #[test]
    fn async_function_starts_at_async() {
        let source = "async def f(a) -> int:\n    pass\n";
        let Some(found) = found(source, DefinitionRule::FunctionDefRaw) else {
            panic!("no match");
        };
        assert!(matches!(
            node_of(&found),
            Some((
                NodeKind::Stmt(Stmt::AsyncFunctionDef {
                    returns: Some(_),
                    ..
                }),
                (0, 31)
            ))
        ));
    }

    #[test]
    fn raw_rules_refuse_a_decorator() {
        assert!(found("@a\ndef f(): pass\n", DefinitionRule::FunctionDefRaw).is_none());
        assert!(found("@a\nclass C: pass\n", DefinitionRule::ClassDefRaw).is_none());
    }

    #[test]
    fn decorators_before_the_wrong_definition_do_not_match() {
        assert!(found("@a\nclass C: pass\n", DefinitionRule::FunctionDef).is_none());
        assert!(found("@a\ndef f(): pass\n", DefinitionRule::ClassDef).is_none());
        assert!(found("@a\nx = 1\n", DefinitionRule::FunctionDef).is_none());
    }

    #[test]
    fn class_keeps_bases_and_keywords() {
        let source = "@d\nclass C(A, *B, k=1, **kw):\n    x = 1\n    y = 2\n";
        let Some(found) = found(source, DefinitionRule::ClassDef) else {
            panic!("no match");
        };
        let Some((
            NodeKind::Stmt(Stmt::ClassDef {
                bases,
                keywords,
                body,
                decorator_list,
                ..
            }),
            range,
        )) = node_of(&found)
        else {
            panic!("not a class");
        };
        assert_eq!(
            (bases.len, keywords.len, body.len, decorator_list.len),
            (2, 2, 2, 1)
        );
        assert_eq!(range, (3, source.len() - 1));
    }

    #[test]
    fn class_without_parentheses_has_no_bases() {
        let Some(found) = found("class C: pass\n", DefinitionRule::ClassDefRaw) else {
            panic!("no match");
        };
        assert!(matches!(
            node_of(&found),
            Some((NodeKind::Stmt(Stmt::ClassDef { bases, keywords, .. }), (0, 13)))
                if bases.len == 0 && keywords.len == 0
        ));
    }

    #[test]
    fn unclosed_class_arguments_do_not_match() {
        assert!(found("class C(A: pass\n", DefinitionRule::ClassDefRaw).is_none());
        assert!(found("class C(A) pass\n", DefinitionRule::ClassDefRaw).is_none());
    }

    #[test]
    fn type_comment_rule_never_matches() {
        assert!(found("x\n", DefinitionRule::FuncTypeComment).is_none());
        assert!(found("\n", DefinitionRule::FuncTypeComment).is_none());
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

    fn nested(header: &str, decorators: &str, depth: usize) -> String {
        let mut source = String::new();
        for level in 0..depth {
            let pad = " ".repeat(level);
            for line in decorators.lines() {
                source.push_str(&[pad.as_str(), line, "\n"].concat());
            }
            source.push_str(&[pad.as_str(), header, "\n"].concat());
        }
        source.push_str(&" ".repeat(depth));
        source.push_str("x = =\n");
        source
    }

    #[test]
    fn nested_definitions_are_refused_in_linear_time() {
        for header in [
            "def f():",
            "async def f(a, b=1, *c, **d) -> int:",
            "class C:",
            "class C(A, k=1):",
        ] {
            for decorators in ["", "@d\n", "@d\n@e(1)\n"] {
                refused_quickly(&nested(header, decorators, 40));
            }
        }
    }

    #[test]
    fn nested_definitions_with_a_refused_decorated_body_are_refused_in_linear_time() {
        let mut source = String::new();
        for level in 0..40 {
            let pad = " ".repeat(level);
            source.push_str(&[pad.as_str(), "@d\n", pad.as_str(), "def f():\n"].concat());
            source.push_str(&[pad.as_str(), " @e\n", pad.as_str(), " class C:\n"].concat());
        }
        source.push_str(&" ".repeat(80));
        source.push_str("x = =\n");
        refused_quickly(&source);
    }
}
