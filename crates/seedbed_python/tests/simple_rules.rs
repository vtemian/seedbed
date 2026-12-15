#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, StatementRule, TargetRule};
    use seedbed_python::{
        Expr, ExprContext, NodeId, NodeKind, RuleMatch, RuleValue, Stmt, Tree, tokenize,
    };

    fn run_rule(source: &str, rule: Rule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()
    }

    fn run(source: &str, rule: StatementRule) -> Option<RuleMatch> {
        run_rule(source, Rule::Statement(rule))
    }

    fn node(tree: &Tree, id: NodeId) -> Option<&NodeKind> {
        let at = usize::try_from(id.0).ok()?;
        tree.nodes.get(at).map(|node| &node.kind)
    }

    fn context(tree: &Tree, id: NodeId) -> &'static str {
        let Some(NodeKind::Expr(expr)) = node(tree, id) else {
            return "?";
        };
        let ctx = if let Expr::Name { ctx, .. }
        | Expr::Attribute { ctx, .. }
        | Expr::Subscript { ctx, .. }
        | Expr::Tuple { ctx, .. }
        | Expr::List { ctx, .. } = expr
        {
            *ctx
        } else {
            return "-";
        };
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
            ExprContext::Del => "Del",
        }
    }

    fn contexts(tree: &Tree, start: u32, len: u32) -> String {
        let mut parts = Vec::new();
        let mut index = start;
        while index < start + len {
            let id = usize::try_from(index)
                .ok()
                .and_then(|at| tree.lists.get(at).copied());
            parts.push(id.map_or("?", |id| context(tree, id)));
            index += 1;
        }
        parts.join(",")
    }

    fn names(source: &str, tree: &Tree, start: u32, len: u32) -> String {
        let mut parts = Vec::new();
        let mut index = start;
        while index < start + len {
            let range = usize::try_from(index)
                .ok()
                .and_then(|at| tree.identifiers.get(at).copied());
            parts.push(range.map_or("?", |range| &source[range.start..range.end]));
            index += 1;
        }
        parts.join(",")
    }

    fn shape(source: &str, rule: StatementRule) -> Option<String> {
        let found = run(source, rule)?;
        let RuleValue::Node(id) = found.value else {
            return None;
        };
        let tree = &found.tree;
        let range = tree.nodes.get(usize::try_from(id.0).ok()?)?.range;
        let NodeKind::Stmt(stmt) = node(tree, id)? else {
            return None;
        };
        let detail = match stmt {
            Stmt::Global { names: list } => {
                format!("Global {}", names(source, tree, list.start, list.len))
            }
            Stmt::Nonlocal { names: list } => {
                format!("Nonlocal {}", names(source, tree, list.start, list.len))
            }
            Stmt::Delete { targets } => {
                format!("Delete {}", contexts(tree, targets.start, targets.len))
            }
            Stmt::Assert { msg, .. } => format!("Assert msg={}", msg.is_some()),
            Stmt::Expr { value } => match node(tree, *value) {
                Some(NodeKind::Expr(Expr::Yield { value })) => {
                    format!("Yield value={}", value.is_some())
                }
                Some(NodeKind::Expr(Expr::YieldFrom { .. })) => "YieldFrom".into(),
                _ => "Expr".into(),
            },
            Stmt::TypeAlias {
                name, type_params, ..
            } => format!(
                "TypeAlias {} params={}",
                context(tree, *name),
                type_params.len
            ),
            Stmt::FunctionDef { .. }
            | Stmt::AsyncFunctionDef { .. }
            | Stmt::ClassDef { .. }
            | Stmt::Return { .. }
            | Stmt::Assign { .. }
            | Stmt::AugAssign { .. }
            | Stmt::AnnAssign { .. }
            | Stmt::For { .. }
            | Stmt::AsyncFor { .. }
            | Stmt::While { .. }
            | Stmt::If { .. }
            | Stmt::With { .. }
            | Stmt::AsyncWith { .. }
            | Stmt::Match { .. }
            | Stmt::Raise { .. }
            | Stmt::Try { .. }
            | Stmt::TryStar { .. }
            | Stmt::Import { .. }
            | Stmt::ImportFrom { .. }
            | Stmt::Pass
            | Stmt::Break
            | Stmt::Continue => "?".into(),
        };
        Some(format!(
            "{detail} {}..{} end {}",
            range.start, range.end, found.end
        ))
    }

    #[test]
    fn global_and_nonlocal_gather_names() {
        assert_eq!(
            shape("global a\n", StatementRule::GlobalStmt),
            Some("Global a 0..8 end 8".into())
        );
        assert_eq!(
            shape("global a, b ,c\n", StatementRule::GlobalStmt),
            Some("Global a,b,c 0..14 end 14".into())
        );
        assert_eq!(
            shape("nonlocal x, y\n", StatementRule::NonlocalStmt),
            Some("Nonlocal x,y 0..13 end 13".into())
        );
        assert_eq!(
            shape("global a;\n", StatementRule::GlobalStmt),
            Some("Global a 0..8 end 8".into())
        );
    }

    #[test]
    fn a_trailing_comma_is_left_unconsumed_and_other_tokens_are_refused() {
        assert_eq!(
            shape("global a,\n", StatementRule::GlobalStmt),
            Some("Global a 0..8 end 8".into())
        );
        assert_eq!(shape("global\n", StatementRule::GlobalStmt), None);
        assert_eq!(shape("global 1\n", StatementRule::GlobalStmt), None);
        assert_eq!(
            shape("global a.b\n", StatementRule::GlobalStmt).map(|s| s.contains("a ")),
            Some(true)
        );
        assert_eq!(shape("nonlocal\n", StatementRule::NonlocalStmt), None);
        assert_eq!(shape("global a\n", StatementRule::NonlocalStmt), None);
    }

    #[test]
    fn del_targets_are_in_del_context() {
        assert_eq!(
            shape("del a, b[0], c.d, (e, f), [g]\n", StatementRule::DelStmt),
            Some("Delete Del,Del,Del,Del,Del 0..29 end 29".into())
        );
        assert_eq!(
            shape("del ()\n", StatementRule::DelStmt),
            Some("Delete Del 0..6 end 6".into())
        );
    }

    #[test]
    fn del_needs_a_semicolon_or_a_newline_after_the_targets() {
        assert_eq!(
            shape("del a;\n", StatementRule::DelStmt),
            Some("Delete Del 0..5 end 5".into())
        );
        assert_eq!(
            shape("del a  # c\n", StatementRule::DelStmt),
            Some("Delete Del 0..5 end 5".into())
        );
        assert_eq!(
            shape("del a,\n", StatementRule::DelStmt),
            Some("Delete Del 0..6 end 6".into())
        );
        assert_eq!(shape("del a b\n", StatementRule::DelStmt), None);
        assert_eq!(shape("del a = 1\n", StatementRule::DelStmt), None);
        assert_eq!(shape("del a)\n", StatementRule::DelStmt), None);
        assert_eq!(shape("del f()\n", StatementRule::DelStmt), None);
        assert_eq!(shape("del\n", StatementRule::DelStmt), None);
    }

    #[test]
    fn the_del_lookahead_does_not_consume_the_semicolon() {
        let found = run("del a; del b\n", StatementRule::SimpleStmts);
        assert_eq!(found.map(|found| found.end), Some(13));
        let found = run_rule("a, b\n", Rule::Target(TargetRule::DelTargets));
        assert_eq!(found.map(|found| found.end), Some(4));
    }

    #[test]
    fn yield_statement_wraps_the_yield_expression() {
        assert_eq!(
            shape("yield\n", StatementRule::YieldStmt),
            Some("Yield value=false 0..5 end 5".into())
        );
        assert_eq!(
            shape("yield x\n", StatementRule::YieldStmt),
            Some("Yield value=true 0..7 end 7".into())
        );
        assert_eq!(
            shape("yield from y\n", StatementRule::YieldStmt),
            Some("YieldFrom 0..12 end 12".into())
        );
        assert_eq!(
            shape("yield from\n", StatementRule::YieldStmt),
            Some("Yield value=false 0..5 end 5".into())
        );
        assert_eq!(shape("x\n", StatementRule::YieldStmt), None);
    }

    #[test]
    fn assert_has_an_optional_message() {
        assert_eq!(
            shape("assert x\n", StatementRule::AssertStmt),
            Some("Assert msg=false 0..8 end 8".into())
        );
        assert_eq!(
            shape("assert x, 'm'\n", StatementRule::AssertStmt),
            Some("Assert msg=true 0..13 end 13".into())
        );
        assert_eq!(
            shape("assert x,\n", StatementRule::AssertStmt),
            Some("Assert msg=false 0..8 end 8".into())
        );
        assert_eq!(shape("assert\n", StatementRule::AssertStmt), None);
        assert_eq!(
            shape("assert x, y, z\n", StatementRule::AssertStmt).map(|s| s.contains("msg=true")),
            Some(true)
        );
    }

    #[test]
    fn type_alias_binds_a_store_name_and_an_empty_parameter_list() {
        assert_eq!(
            shape("type X = int\n", StatementRule::TypeAlias),
            Some("TypeAlias Store params=0 0..12 end 12".into())
        );
        assert_eq!(
            shape("type x = 1 \n", StatementRule::TypeAlias),
            Some("TypeAlias Store params=0 0..10 end 10".into())
        );
        assert_eq!(shape("type = 5\n", StatementRule::TypeAlias), None);
        assert_eq!(shape("type(x)\n", StatementRule::TypeAlias), None);
        assert_eq!(shape("type X\n", StatementRule::TypeAlias), None);
        assert_eq!(shape("type X =\n", StatementRule::TypeAlias), None);
        assert_eq!(shape("typed X = 1\n", StatementRule::TypeAlias), None);
        assert_eq!(
            shape("type X[T] = int\n", StatementRule::TypeAlias),
            Some("TypeAlias Store params=1 0..15 end 15".into())
        );
        assert_eq!(shape("type X[] = int\n", StatementRule::TypeAlias), None);
    }

    #[test]
    fn simple_statement_falls_through_from_type_alias() {
        assert_eq!(
            run("type = 5\n", StatementRule::SimpleStmt).map(|found| found.end),
            Some(8)
        );
        assert_eq!(
            run("type(x)\n", StatementRule::SimpleStmt).map(|found| found.end),
            Some(7)
        );
        assert_eq!(
            run("type X = int\n", StatementRule::SimpleStmt).map(|found| found.end),
            Some(12)
        );
    }
}
