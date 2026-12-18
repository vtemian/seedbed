#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ExpressionRule1, Rule};
    use seedbed_python::{Expr, NodeId, NodeKind, RuleMatch, RuleValue, Tree, tokenize};

    fn run(source: &str, rule: ExpressionRule1) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Expression1(rule))
            .ok()
            .flatten()
    }

    fn label(tree: &Tree, id: NodeId) -> String {
        let Some(node) = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i)) else {
            return String::from("?");
        };
        let NodeKind::Expr(expr) = &node.kind else {
            return String::from("?");
        };
        match expr {
            Expr::Name { .. } => String::from("Name"),
            Expr::NamedExpr { .. } => String::from("NamedExpr"),
            Expr::Starred { value, .. } => format!("Starred({})", label(tree, *value)),
            Expr::Tuple { elts, .. } => format!("Tuple[{}]", items(tree, elts.start, elts.len)),
            Expr::Yield { value: None } => String::from("Yield"),
            Expr::Yield { value: Some(v) } => format!("Yield({})", label(tree, *v)),
            Expr::YieldFrom { value } => format!("YieldFrom({})", label(tree, *value)),
            Expr::BoolOp { .. }
            | Expr::BinOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Dict { .. }
            | Expr::Set { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Await { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::Constant { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. }
            | Expr::List { .. }
            | Expr::Slice { .. } => String::from("Other"),
        }
    }

    fn items(tree: &Tree, start: u32, len: u32) -> String {
        let begin = usize::try_from(start).unwrap_or(0);
        let count = usize::try_from(len).unwrap_or(0);
        let ids = tree.lists.get(begin..begin + count).unwrap_or(&[]);
        let labels: Vec<String> = ids.iter().map(|id| label(tree, *id)).collect();
        labels.join(",")
    }

    fn node(source: &str, rule: ExpressionRule1) -> Option<(String, usize)> {
        let found = run(source, rule)?;
        let RuleValue::Node(id) = &found.value else {
            return None;
        };
        Some((label(&found.tree, *id), found.end))
    }

    fn nodes(source: &str, rule: ExpressionRule1) -> Option<(String, usize)> {
        let found = run(source, rule)?;
        let RuleValue::Nodes(ids) = &found.value else {
            return None;
        };
        let labels: Vec<String> = ids.iter().map(|id| label(&found.tree, *id)).collect();
        Some((labels.join(","), found.end))
    }

    fn expect(source: &str, rule: ExpressionRule1, label: &str, end: usize) {
        assert_eq!(
            node(source, rule),
            Some((String::from(label), end)),
            "{source:?}"
        );
    }

    fn expect_nodes(source: &str, label: &str, end: usize) {
        let rule = ExpressionRule1::StarNamedExpressions;
        assert_eq!(
            nodes(source, rule),
            Some((String::from(label), end)),
            "{source:?}"
        );
    }

    #[test]
    fn expressions_builds_tuples_and_falls_back_to_one_expression() {
        let rule = ExpressionRule1::Expressions;
        expect("a\n", rule, "Name", 1);
        expect("a,\n", rule, "Tuple[Name]", 2);
        expect("a, b\n", rule, "Tuple[Name,Name]", 4);
        expect("a, b,\n", rule, "Tuple[Name,Name]", 5);
        expect("a, b, c\n", rule, "Tuple[Name,Name,Name]", 7);
        expect("a, b c\n", rule, "Tuple[Name,Name]", 4);
    }

    #[test]
    fn expressions_takes_no_star_and_no_walrus() {
        let rule = ExpressionRule1::Expressions;
        assert!(run("*a\n", rule).is_none());
        assert!(run(", a\n", rule).is_none());
        expect("a, *b\n", rule, "Tuple[Name]", 2);
        expect("a, x := 1\n", rule, "Tuple[Name,Name]", 4);
    }

    #[test]
    fn star_named_expression_matches_a_star_or_a_named_expression() {
        let rule = ExpressionRule1::StarNamedExpression;
        expect("a\n", rule, "Name", 1);
        expect("*a\n", rule, "Starred(Name)", 2);
        expect("*a | b\n", rule, "Starred(Other)", 6);
        expect("x := 1\n", rule, "NamedExpr", 6);
        expect("a, b\n", rule, "Name", 1);
    }

    #[test]
    fn star_named_expression_without_a_match() {
        let rule = ExpressionRule1::StarNamedExpression;
        assert!(run("*\n", rule).is_none());
        assert!(run("* *a\n", rule).is_none());
        assert!(run("**a\n", rule).is_none());
        assert!(run(")\n", rule).is_none());
        assert!(run(",\n", rule).is_none());
    }

    #[test]
    fn star_named_expressions_returns_the_list() {
        expect_nodes("a\n", "Name", 1);
        expect_nodes("a,\n", "Name", 2);
        expect_nodes("a, b\n", "Name,Name", 4);
        expect_nodes("a, b,\n", "Name,Name", 5);
        expect_nodes("*a\n", "Starred(Name)", 2);
        expect_nodes("*a, b,\n", "Starred(Name),Name", 6);
        expect_nodes("x := 1, *y\n", "NamedExpr,Starred(Name)", 10);
        expect_nodes("a, b c\n", "Name,Name", 4);
    }

    #[test]
    fn star_named_expressions_needs_a_first_element() {
        let rule = ExpressionRule1::StarNamedExpressions;
        assert!(run(",\n", rule).is_none());
        assert!(run(")\n", rule).is_none());
        assert!(run("\n", rule).is_none());
        expect_nodes("a, , b\n", "Name", 2);
    }

    #[test]
    fn yield_expr_matches_both_forms() {
        let rule = ExpressionRule1::YieldExpr;
        expect("yield\n", rule, "Yield", 5);
        expect("yield a\n", rule, "Yield(Name)", 7);
        expect("yield a, b\n", rule, "Yield(Tuple[Name,Name])", 10);
        expect(
            "yield *a, b\n",
            rule,
            "Yield(Tuple[Starred(Name),Name])",
            11,
        );
        expect("yield a,\n", rule, "Yield(Tuple[Name])", 8);
        expect("yield from a\n", rule, "YieldFrom(Name)", 12);
        expect("yield from a, b\n", rule, "YieldFrom(Name)", 12);
    }

    #[test]
    fn yield_expr_without_a_match() {
        let rule = ExpressionRule1::YieldExpr;
        assert!(run("a\n", rule).is_none());
        assert!(run("from a\n", rule).is_none());
        expect("yield from\n", rule, "Yield", 5);
        expect("yield from *a\n", rule, "Yield", 5);
        expect("yield x := 1\n", rule, "Yield(Name)", 7);
    }
}
