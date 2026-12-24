#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, StatementRule};
    use seedbed_python::{
        Expr, ExprContext, NodeId, NodeKind, Operator, RuleMatch, RuleValue, Stmt, Tree, tokenize,
    };

    fn run(source: &str, rule: StatementRule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Statement(rule))
            .ok()
            .flatten()
    }

    fn operator(op: Operator) -> &'static str {
        match op {
            Operator::Add => "Add",
            Operator::Sub => "Sub",
            Operator::Mult => "Mult",
            Operator::MatMult => "MatMult",
            Operator::Div => "Div",
            Operator::Mod => "Mod",
            Operator::Pow => "Pow",
            Operator::LShift => "LShift",
            Operator::RShift => "RShift",
            Operator::BitOr => "BitOr",
            Operator::BitXor => "BitXor",
            Operator::BitAnd => "BitAnd",
            Operator::FloorDiv => "FloorDiv",
        }
    }

    fn context(tree: &Tree, id: NodeId) -> &'static str {
        let node = usize::try_from(id.0).ok().and_then(|at| tree.nodes.get(at));
        let Some(NodeKind::Expr(expr)) = node.map(|node| &node.kind) else {
            return "?";
        };
        let ctx = if let Expr::Name { ctx, .. }
        | Expr::Attribute { ctx, .. }
        | Expr::Subscript { ctx, .. }
        | Expr::Tuple { ctx, .. }
        | Expr::List { ctx, .. }
        | Expr::Starred { ctx, .. } = expr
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

    fn shape(source: &str, rule: StatementRule) -> Option<String> {
        let found = run(source, rule)?;
        let RuleValue::Node(id) = found.value else {
            return None;
        };
        let node = found.tree.nodes.get(usize::try_from(id.0).ok()?)?;
        let NodeKind::Stmt(stmt) = &node.kind else {
            return None;
        };
        let detail = if let Stmt::AnnAssign {
            target,
            value,
            simple,
            ..
        } = stmt
        {
            format!(
                "AnnAssign {} simple={simple} value={}",
                context(&found.tree, *target),
                value.is_some()
            )
        } else if let Stmt::Assign { targets, .. } = stmt {
            format!("Assign targets={}", targets.len)
        } else if let Stmt::AugAssign { target, op, .. } = stmt {
            format!(
                "AugAssign {} {}",
                context(&found.tree, *target),
                operator(*op)
            )
        } else if let Stmt::Return { value } = stmt {
            format!("Return value={}", value.is_some())
        } else if let Stmt::Break = stmt {
            "Break".into()
        } else if let Stmt::Continue = stmt {
            "Continue".into()
        } else {
            "?".into()
        };
        Some(format!(
            "{detail} {}..{} end {}",
            node.range.start, node.range.end, found.end
        ))
    }

    #[test]
    fn annotated_name_is_simple_and_the_value_is_optional() {
        assert_eq!(
            shape("x: int\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=1 value=false 0..6 end 6".into())
        );
        assert_eq!(
            shape("x: int = 1\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=1 value=true 0..10 end 10".into())
        );
        assert_eq!(
            shape("x: int = yield\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=1 value=true 0..14 end 14".into())
        );
        assert_eq!(
            shape("x: int =\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=1 value=false 0..6 end 6".into())
        );
    }

    #[test]
    fn annotated_target_is_not_simple() {
        assert_eq!(
            shape("(x): int = 1\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=0 value=true 0..12 end 12".into())
        );
        assert_eq!(
            shape("a.b: int\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=0 value=false 0..8 end 8".into())
        );
        assert_eq!(
            shape("a[0]: int = 2\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=0 value=true 0..13 end 13".into())
        );
        assert_eq!(
            shape("((a.b)): int\n", StatementRule::Assignment),
            Some("AnnAssign Store simple=0 value=false 0..12 end 12".into())
        );
        assert_eq!(shape("(a).b: int\n", StatementRule::Assignment), None);
        assert_eq!(shape("(a, b): int\n", StatementRule::Assignment), None);
        assert_eq!(shape("[a]: int\n", StatementRule::Assignment), None);
    }

    #[test]
    fn chained_targets_fill_one_list() {
        assert_eq!(
            shape("x = 1\n", StatementRule::Assignment),
            Some("Assign targets=1 0..5 end 5".into())
        );
        assert_eq!(
            shape("x = y = z = 1\n", StatementRule::Assignment),
            Some("Assign targets=3 0..13 end 13".into())
        );
        assert_eq!(
            shape("a, b = c, d = e\n", StatementRule::Assignment),
            Some("Assign targets=2 0..15 end 15".into())
        );
        assert_eq!(
            shape("x = yield 1\n", StatementRule::Assignment),
            Some("Assign targets=1 0..11 end 11".into())
        );
        assert_eq!(
            shape("*a, = b\n", StatementRule::Assignment),
            Some("Assign targets=1 0..7 end 7".into())
        );
    }

    #[test]
    fn chained_assignment_stops_before_a_dangling_equal() {
        assert_eq!(shape("x = 1 = 2\n", StatementRule::Assignment), None);
        assert_eq!(shape("x = \n", StatementRule::Assignment), None);
        assert_eq!(shape("f() = 1\n", StatementRule::Assignment), None);
        assert_eq!(shape("1 = x\n", StatementRule::Assignment), None);
        assert_eq!(shape("x\n", StatementRule::Assignment), None);
    }

    #[test]
    fn augmented_assignment_reads_a_single_target() {
        assert_eq!(
            shape("x += 1\n", StatementRule::Assignment),
            Some("AugAssign Store Add 0..6 end 6".into())
        );
        assert_eq!(
            shape("a.b **= 2\n", StatementRule::Assignment),
            Some("AugAssign Store Pow 0..9 end 9".into())
        );
        assert_eq!(
            shape("(a)[0] //= yield\n", StatementRule::Assignment),
            Some("AugAssign Store FloorDiv 0..16 end 16".into())
        );
        assert_eq!(shape("a, b += 1\n", StatementRule::Assignment), None);
        assert_eq!(shape("x +=\n", StatementRule::Assignment), None);
        assert_eq!(shape("f() += 1\n", StatementRule::Assignment), None);
    }

    #[test]
    fn augassign_gives_each_operator() {
        for (text, name) in [
            ("+=", "Add"),
            ("-=", "Sub"),
            ("*=", "Mult"),
            ("@=", "MatMult"),
            ("/=", "Div"),
            ("%=", "Mod"),
            ("&=", "BitAnd"),
            ("|=", "BitOr"),
            ("^=", "BitXor"),
            ("<<=", "LShift"),
            (">>=", "RShift"),
            ("**=", "Pow"),
            ("//=", "FloorDiv"),
        ] {
            let source = format!("{text}\n");
            let found = run(&source, StatementRule::Augassign);
            let Some(RuleMatch {
                value: RuleValue::Operator(op),
                end,
                ..
            }) = found
            else {
                panic!("{text} gave no operator");
            };
            assert_eq!(operator(op), name);
            assert_eq!(end, text.len());
        }
        assert!(run("=\n", StatementRule::Augassign).is_none());
        assert!(run("==\n", StatementRule::Augassign).is_none());
        assert!(run(":=\n", StatementRule::Augassign).is_none());
    }

    #[test]
    fn return_takes_an_optional_star_expressions() {
        assert_eq!(
            shape("return\n", StatementRule::ReturnStmt),
            Some("Return value=false 0..6 end 6".into())
        );
        assert_eq!(
            shape("return 1, 2\n", StatementRule::ReturnStmt),
            Some("Return value=true 0..11 end 11".into())
        );
        assert_eq!(
            shape("return *a, b  # c\n", StatementRule::ReturnStmt),
            Some("Return value=true 0..12 end 12".into())
        );
        assert_eq!(
            shape("return;\n", StatementRule::ReturnStmt),
            Some("Return value=false 0..6 end 6".into())
        );
        assert_eq!(shape("pass\n", StatementRule::ReturnStmt), None);
    }

    #[test]
    fn break_and_continue_are_one_token() {
        assert_eq!(
            shape("break\n", StatementRule::BreakStmt),
            Some("Break 0..5 end 5".into())
        );
        assert_eq!(
            shape("continue\n", StatementRule::ContinueStmt),
            Some("Continue 0..8 end 8".into())
        );
        assert_eq!(shape("continue\n", StatementRule::BreakStmt), None);
        assert_eq!(shape("break\n", StatementRule::ContinueStmt), None);
    }
}
