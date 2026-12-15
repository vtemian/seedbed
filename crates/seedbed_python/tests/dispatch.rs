#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{DefinitionRule, ExpressionRule2, Rule, StatementRule};
    use seedbed_python::{Expr, Mod, NodeKind, ParseError, RuleMatch, RuleValue, Stmt, tokenize};

    fn run(source: &str, rule: Rule) -> Result<Option<RuleMatch>, ParseError> {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return Err(ParseError::InvalidSyntax { offset: 0 });
        };
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
    }

    fn matched(source: &str, rule: Rule) -> Option<RuleMatch> {
        run(source, rule).ok().flatten()
    }

    fn node_kind(found: &RuleMatch) -> Option<&NodeKind> {
        match &found.value {
            RuleValue::Node(id) => found
                .tree
                .nodes
                .get(usize::try_from(id.0).ok()?)
                .map(|node| &node.kind),
            RuleValue::Nodes(_)
            | RuleValue::Comparison(..)
            | RuleValue::Arguments(..)
            | RuleValue::Pair(..)
            | RuleValue::Pairs(..)
            | RuleValue::Parameter(..)
            | RuleValue::SlashDefaults(..)
            | RuleValue::StarParameters(..)
            | RuleValue::Lookahead
            | RuleValue::Operator(_) => None,
        }
    }

    #[test]
    fn sum_matches_an_addition() {
        let found = matched("x + 1\n", Rule::Expression2(ExpressionRule2::Sum)).unwrap();
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::Expr(Expr::BinOp { .. }))
        ));
        assert_eq!(found.end, 5);
    }

    #[test]
    fn pass_stmt_matches_pass() {
        let found = matched("pass\n", Rule::Statement(StatementRule::PassStmt)).unwrap();
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::Stmt(Stmt::Pass))
        ));
        assert_eq!(found.end, 4);
    }

    #[test]
    fn pass_stmt_does_not_match_an_expression() {
        let result = run("x\n", Rule::Statement(StatementRule::PassStmt));
        assert!(matches!(result, Ok(None)));
    }

    #[test]
    fn file_matches_a_module() {
        let found = matched("pass\nx + 1\n", Rule::Statement(StatementRule::File)).unwrap();
        assert!(matches!(
            node_kind(&found),
            Some(NodeKind::Mod(Mod::Module { .. }))
        ));
    }

    #[test]
    fn statements_returns_a_list() {
        let found = matched("pass\nx\n", Rule::Statement(StatementRule::Statements)).unwrap();
        assert!(matches!(found.value, RuleValue::Nodes(ref nodes) if nodes.len() == 2));
    }

    #[test]
    fn a_stub_matches_nothing() {
        let result = run(
            "def f(): pass\n",
            Rule::Definition(DefinitionRule::FunctionDef),
        );
        assert!(matches!(result, Ok(None)));
        let result = run("a, b\n", Rule::Expression2(ExpressionRule2::Tuple));
        assert!(matches!(result, Ok(None)));
    }

    #[test]
    fn a_token_list_without_an_end_marker_is_refused() {
        let result = seedbed_python::parse_rule(b"", &[], Rule::Statement(StatementRule::PassStmt));
        assert!(matches!(result, Err(ParseError::InvalidSyntax { .. })));
    }
}
