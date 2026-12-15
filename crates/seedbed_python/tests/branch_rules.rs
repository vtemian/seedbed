#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{CompoundRule, Rule, StatementRule};
    use seedbed_python::{
        Expr, NodeId, NodeKind, ParseError, RuleMatch, RuleValue, Stmt, Tree, tokenize,
    };

    fn run(source: &str, rule: Rule) -> Result<Option<RuleMatch>, ParseError> {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return Ok(None);
        };
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
    }

    fn compound(source: &str, rule: CompoundRule) -> Result<Option<RuleMatch>, ParseError> {
        run(source, Rule::Compound(rule))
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

    fn lengths(found: &RuleMatch) -> Option<(u32, u32)> {
        let id = node_of(found)?;
        let NodeKind::Stmt(Stmt::If { body, orelse, .. } | Stmt::While { body, orelse, .. }) =
            kind(&found.tree, id)?
        else {
            return None;
        };
        Some((body.len, orelse.len))
    }

    fn orelse_first(found: &RuleMatch) -> Option<NodeId> {
        let id = node_of(found)?;
        let NodeKind::Stmt(Stmt::If { orelse, .. } | Stmt::While { orelse, .. }) =
            kind(&found.tree, id)?
        else {
            return None;
        };
        let at = usize::try_from(orelse.start).ok()?;
        found.tree.lists.get(at).copied()
    }

    #[test]
    fn if_ends_at_the_last_statement_of_its_last_block() {
        let found = compound("if x:\n    pass\nelse:\n    y\nz\n", CompoundRule::IfStmt)
            .ok()
            .flatten();
        let id = found.as_ref().and_then(node_of);
        assert_eq!(
            id.zip(found.as_ref())
                .and_then(|(id, found)| range(&found.tree, id)),
            Some((0, 26))
        );
        assert_eq!(found.as_ref().and_then(lengths), Some((1, 1)));
    }

    #[test]
    fn if_with_a_one_line_body_ends_before_the_newline() {
        let found = compound("if x: a; b\ny\n", CompoundRule::IfStmt)
            .ok()
            .flatten();
        let id = found.as_ref().and_then(node_of);
        assert_eq!(
            id.zip(found.as_ref())
                .and_then(|(id, found)| range(&found.tree, id)),
            Some((0, 10))
        );
        assert_eq!(found.as_ref().and_then(lengths), Some((2, 0)));
    }

    #[test]
    fn elif_becomes_the_only_statement_of_the_orelse() {
        let found = compound(
            "if a:\n    b\nelif c:\n    d\nelse:\n    e\n",
            CompoundRule::IfStmt,
        )
        .ok()
        .flatten();
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(lengths(&found), Some((1, 1)));
        let inner = orelse_first(&found);
        assert_eq!(inner.and_then(|id| range(&found.tree, id)), Some((12, 37)));
        let inner_kind = inner.and_then(|id| kind(&found.tree, id));
        assert!(matches!(inner_kind, Some(NodeKind::Stmt(Stmt::If { .. }))));
    }

    #[test]
    fn elif_rule_starts_at_the_keyword() {
        assert!(matches!(
            compound("elif x:\n    pass\n", CompoundRule::ElifStmt),
            Ok(Some(_))
        ));
        assert!(matches!(
            compound("if x:\n    pass\n", CompoundRule::ElifStmt),
            Ok(None)
        ));
        assert!(matches!(
            compound("elif x:\n    pass\n", CompoundRule::IfStmt),
            Ok(None)
        ));
    }

    #[test]
    fn else_block_returns_the_statements_of_its_block() {
        let found = compound("else:\n    a\n    b\n", CompoundRule::ElseBlock)
            .ok()
            .flatten();
        assert!(matches!(
            found.as_ref().map(|found| &found.value),
            Some(RuleValue::Nodes(nodes)) if nodes.len() == 2
        ));
        let found = compound("else: a; b; c\n", CompoundRule::ElseBlock)
            .ok()
            .flatten();
        assert!(matches!(
            found.as_ref().map(|found| &found.value),
            Some(RuleValue::Nodes(nodes)) if nodes.len() == 3
        ));
        assert!(matches!(
            compound("if x: pass\n", CompoundRule::ElseBlock),
            Ok(None)
        ));
    }

    #[test]
    fn else_without_a_colon_is_a_hard_failure_at_the_next_token() {
        assert!(matches!(
            compound("else pass\n", CompoundRule::ElseBlock),
            Err(ParseError::InvalidSyntax { offset: 5 })
        ));
        assert!(matches!(
            compound("else\n", CompoundRule::ElseBlock),
            Err(ParseError::InvalidSyntax { offset: 4 })
        ));
        assert!(matches!(
            compound("if x:\n    pass\nelse pass\n", CompoundRule::IfStmt),
            Err(ParseError::InvalidSyntax { offset: 20 })
        ));
        assert!(matches!(
            compound("while x:\n    pass\nelse\n", CompoundRule::WhileStmt),
            Err(ParseError::InvalidSyntax { .. })
        ));
    }

    #[test]
    fn block_reads_a_simple_statement_line() {
        let found = compound("a; b\n", CompoundRule::Block).ok().flatten();
        assert!(matches!(
            found.as_ref().map(|found| &found.value),
            Some(RuleValue::Nodes(nodes)) if nodes.len() == 2
        ));
        assert!(matches!(compound("\n", CompoundRule::Block), Ok(None)));
    }

    #[test]
    fn block_after_a_header_reads_an_indented_run() {
        let found = compound(
            "while x:\n    a\n    b\n    c\nd\n",
            CompoundRule::WhileStmt,
        )
        .ok()
        .flatten();
        assert_eq!(found.as_ref().and_then(lengths), Some((3, 0)));
        let found = found.as_ref();
        let id = found.and_then(node_of);
        assert_eq!(
            id.zip(found).and_then(|(id, found)| range(&found.tree, id)),
            Some((0, 26))
        );
    }

    #[test]
    fn decorators_are_a_run_of_expressions() {
        let found = compound("@a\n@b.c(d)\n", CompoundRule::Decorators)
            .ok()
            .flatten();
        let Some(found) = found else {
            panic!("no match");
        };
        assert_eq!(found.end, 11);
        let RuleValue::Nodes(ids) = &found.value else {
            panic!("not a list");
        };
        assert_eq!(ids.len(), 2);
        assert!(matches!(
            ids.first().and_then(|id| kind(&found.tree, *id)),
            Some(NodeKind::Expr(Expr::Name { .. }))
        ));
        assert!(matches!(
            ids.get(1).and_then(|id| kind(&found.tree, *id)),
            Some(NodeKind::Expr(Expr::Call { .. }))
        ));
    }

    #[test]
    fn decorators_stop_before_a_non_decorator_line() {
        let found = compound("@a\nx\n", CompoundRule::Decorators).ok().flatten();
        assert!(matches!(
            found.as_ref().map(|found| &found.value),
            Some(RuleValue::Nodes(nodes)) if nodes.len() == 1
        ));
        assert!(matches!(
            compound("@a b\n", CompoundRule::Decorators),
            Ok(None)
        ));
        assert!(matches!(
            compound("x\n", CompoundRule::Decorators),
            Ok(None)
        ));
    }

    #[test]
    fn while_takes_an_else_block() {
        let found = compound(
            "while x:\n    a\nelse:\n    b\n    c\n",
            CompoundRule::WhileStmt,
        )
        .ok()
        .flatten();
        assert_eq!(found.as_ref().and_then(lengths), Some((1, 2)));
        let id = found.as_ref().and_then(node_of);
        assert_eq!(
            id.zip(found.as_ref())
                .and_then(|(id, found)| range(&found.tree, id)),
            Some((0, 32))
        );
    }

    #[test]
    fn compound_statement_dispatches_on_its_first_token() {
        let rule = Rule::Statement(StatementRule::CompoundStmt);
        assert!(matches!(run("if x: pass\n", rule), Ok(Some(_))));
        assert!(matches!(run("while x: pass\n", rule), Ok(Some(_))));
        assert!(matches!(run("x = 1\n", rule), Ok(None)));
        assert!(matches!(run("def f(): pass\n", rule), Ok(Some(_))));
        assert!(matches!(run("else: pass\n", rule), Ok(None)));
    }
}
