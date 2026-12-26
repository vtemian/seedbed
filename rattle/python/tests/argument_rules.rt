#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ArgumentRule, ExpressionRule2, Rule};
    use seedbed_python::{
        Expr, ExprContext, NodeId, NodeKind, RuleMatch, RuleValue, Token, Tree, tokenize,
    };

    fn run_from(source: &str, skip: usize, rule: Rule) -> Option<RuleMatch> {
        let tokens: Vec<Token> = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens[skip..], rule)
            .ok()
            .flatten()
    }

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        run_from(source, 0, rule)
    }

    fn arguments() -> Rule {
        Rule::Expression2(ExpressionRule2::Arguments)
    }

    fn describe(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        let Some(node) = node else {
            return String::from("?");
        };
        let range = format!("{}..{}", node.range.start, node.range.end);
        match &node.kind {
            NodeKind::Keyword(keyword) => match keyword.arg {
                Some(arg) => format!("kw({}..{})@{range}", arg.start, arg.end),
                None => format!("kw(**)@{range}"),
            },
            NodeKind::Expr(Expr::Starred { ctx, .. }) => {
                let ctx = match ctx {
                    ExprContext::Load => "Load",
                    ExprContext::Store | ExprContext::Del => "other",
                };
                format!("starred({ctx})@{range}")
            }
            NodeKind::Expr(Expr::Name { .. }) => format!("name@{range}"),
            NodeKind::Expr(Expr::NamedExpr { .. }) => format!("walrus@{range}"),
            NodeKind::Expr(_) => format!("expr@{range}"),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Comprehension(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => format!("other@{range}"),
        }
    }

    fn all(tree: &Tree, ids: &[NodeId]) -> String {
        let items: Vec<String> = ids.iter().map(|id| describe(tree, *id)).collect();
        items.join(" ")
    }

    fn pair_shape(source: &str, skip: usize, rule: Rule, end: usize, shape: &str) {
        let Some(found) = run_from(source, skip, rule) else {
            panic!("{source:?} did not match");
        };
        let RuleValue::Arguments(first, second) = &found.value else {
            panic!("{source:?} gave no pair of lists");
        };
        let text = format!("{} | {}", all(&found.tree, first), all(&found.tree, second));
        assert_eq!(text, shape, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn node_shape(source: &str, rule: Rule, end: usize, shape: &str) {
        let Some(found) = run(source, rule) else {
            panic!("{source:?} did not match");
        };
        let RuleValue::Node(id) = &found.value else {
            panic!("{source:?} gave no node");
        };
        assert_eq!(describe(&found.tree, *id), shape, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn refuses(source: &str, skip: usize, rule: Rule) {
        assert!(run_from(source, skip, rule).is_none(), "{source:?}");
    }

    #[test]
    fn arguments_split_positional_and_keywords() {
        pair_shape("(a)\n", 1, arguments(), 2, "name@1..2 | ");
        pair_shape("(a, b,)\n", 1, arguments(), 6, "name@1..2 name@4..5 | ");
        pair_shape("(a=1)\n", 1, arguments(), 4, " | kw(1..2)@1..4");
        pair_shape(
            "(a, *b, c=1, **d)\n",
            1,
            arguments(),
            16,
            "name@1..2 starred(Load)@4..6 | kw(8..9)@8..11 kw(**)@13..16",
        );
    }

    #[test]
    fn arguments_demand_the_closing_parenthesis() {
        refuses("(a=1, b)\n", 1, arguments());
        refuses("(**k, *a)\n", 1, arguments());
        refuses("(a b)\n", 1, arguments());
        refuses("(a,, b)\n", 1, arguments());
    }

    #[test]
    fn args_collect_starred_after_keywords_into_positionals() {
        let rule = Rule::Argument(ArgumentRule::Args);
        pair_shape("a, b\n", 0, rule, 4, "name@0..1 name@3..4 | ");
        pair_shape(
            "a, *b, c=1, *d, e=2, **f\n",
            0,
            Rule::Argument(ArgumentRule::Args),
            24,
            "name@0..1 starred(Load)@3..5 starred(Load)@12..14 | kw(7..8)@7..10 kw(16..17)@16..19 kw(**)@21..24",
        );
        pair_shape(
            "a := 1, b\n",
            0,
            Rule::Argument(ArgumentRule::Args),
            9,
            "walrus@0..6 name@8..9 | ",
        );
        pair_shape(
            "**k, a=1\n",
            0,
            Rule::Argument(ArgumentRule::Args),
            8,
            " | kw(**)@0..3 kw(5..6)@5..8",
        );
    }

    #[test]
    fn args_stop_before_a_positional_that_follows_a_keyword() {
        let rule = Rule::Argument(ArgumentRule::Args);
        pair_shape("a=1, b\n", 0, rule, 3, " | kw(0..1)@0..3");
        refuses(")\n", 0, Rule::Argument(ArgumentRule::Args));
    }

    #[test]
    fn kwargs_keep_one_node_per_keyword_after_a_missing_unpacking_suffix() {
        for text in ["a=1, b=2\n", "a=1, b=2,\n"] {
            let Some(found) = run(text, Rule::Argument(ArgumentRule::Kwargs)) else {
                panic!("expected keyword arguments");
            };
            let count = found
                .tree
                .nodes
                .iter()
                .filter(|node| matches!(node.kind, NodeKind::Keyword(_)))
                .count();
            assert_eq!(count, 2, "{text}");
        }
    }

    #[test]
    fn kwargs_keep_starred_apart_from_keywords() {
        let rule = Rule::Argument(ArgumentRule::Kwargs);
        pair_shape(
            "a=1, *b, **c, d=2\n",
            0,
            rule,
            17,
            "starred(Load)@5..7 | kw(0..1)@0..3 kw(**)@9..12 kw(14..15)@14..17",
        );
        pair_shape(
            "*a, *b\n",
            0,
            Rule::Argument(ArgumentRule::Kwargs),
            6,
            "starred(Load)@0..2 starred(Load)@4..6 | ",
        );
        pair_shape(
            "**a, **b\n",
            0,
            Rule::Argument(ArgumentRule::Kwargs),
            8,
            " | kw(**)@0..3 kw(**)@5..8",
        );
        refuses("a\n", 0, Rule::Argument(ArgumentRule::Kwargs));
        pair_shape(
            "a=1, *b, c\n",
            0,
            Rule::Argument(ArgumentRule::Kwargs),
            7,
            "starred(Load)@5..7 | kw(0..1)@0..3",
        );
    }

    #[test]
    fn starred_expression_builds_a_load_starred() {
        let rule = Rule::Argument(ArgumentRule::StarredExpression);
        node_shape("*a\n", rule, 2, "starred(Load)@0..2");
        node_shape(
            "*a.b if c else d\n",
            Rule::Argument(ArgumentRule::StarredExpression),
            16,
            "starred(Load)@0..16",
        );
        refuses("a\n", 0, Rule::Argument(ArgumentRule::StarredExpression));
        refuses("*\n", 0, Rule::Argument(ArgumentRule::StarredExpression));
        refuses("**a\n", 0, Rule::Argument(ArgumentRule::StarredExpression));
    }

    #[test]
    fn keyword_rules_build_keyword_nodes() {
        let starred = Rule::Argument(ArgumentRule::KwargOrStarred);
        node_shape("a=1\n", starred, 3, "kw(0..1)@0..3");
        node_shape(
            "*a\n",
            Rule::Argument(ArgumentRule::KwargOrStarred),
            2,
            "starred(Load)@0..2",
        );
        refuses("**a\n", 0, Rule::Argument(ArgumentRule::KwargOrStarred));
        let double = Rule::Argument(ArgumentRule::KwargOrDoubleStarred);
        node_shape("a=1\n", double, 3, "kw(0..1)@0..3");
        node_shape(
            "**a\n",
            Rule::Argument(ArgumentRule::KwargOrDoubleStarred),
            3,
            "kw(**)@0..3",
        );
        refuses(
            "*a\n",
            0,
            Rule::Argument(ArgumentRule::KwargOrDoubleStarred),
        );
        refuses(
            "a=\n",
            0,
            Rule::Argument(ArgumentRule::KwargOrDoubleStarred),
        );
    }

    #[test]
    fn calls_and_subscripts_use_the_argument_rules() {
        let found = run(
            "f(a, *b, c=1, **d)\n",
            Rule::Expression2(ExpressionRule2::Primary),
        );
        let Some(found) = found else {
            panic!("call did not match");
        };
        let RuleValue::Node(id) = &found.value else {
            panic!("no node");
        };
        let node = usize::try_from(id.0)
            .ok()
            .and_then(|i| found.tree.nodes.get(i));
        let Some(NodeKind::Expr(Expr::Call { args, keywords, .. })) = node.map(|n| &n.kind) else {
            panic!("not a call");
        };
        assert_eq!((args.len, keywords.len), (2, 2));
        assert_eq!(found.end, 18);
    }
}
