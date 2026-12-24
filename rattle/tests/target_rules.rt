#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, TargetRule};
    use seedbed_python::{Expr, ExprContext, NodeKind, RuleMatch, RuleValue, tokenize};

    fn run(source: &str, rule: TargetRule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Target(rule))
            .ok()
            .flatten()
    }

    fn count(source: &str, rule: TargetRule) -> Option<(usize, usize)> {
        let found = run(source, rule)?;
        if let RuleValue::Nodes(items) = found.value {
            return Some((items.len(), found.end));
        }
        Some((1, found.end))
    }

    #[test]
    fn list_sequence_takes_items_and_a_trailing_comma() {
        assert_eq!(
            count("a, b, c\n", TargetRule::StarTargetsListSeq),
            Some((3, 7))
        );
        assert_eq!(
            count("a, *b,\n", TargetRule::StarTargetsListSeq),
            Some((2, 6))
        );
        assert_eq!(
            count("a,, b\n", TargetRule::StarTargetsListSeq),
            Some((1, 2))
        );
        assert_eq!(count(", a\n", TargetRule::StarTargetsListSeq), None);
    }

    #[test]
    fn tuple_sequence_needs_a_comma() {
        assert_eq!(count("a\n", TargetRule::StarTargetsTupleSeq), None);
        assert_eq!(count("a,\n", TargetRule::StarTargetsTupleSeq), Some((1, 2)));
        assert_eq!(
            count("a, b, c,\n", TargetRule::StarTargetsTupleSeq),
            Some((3, 8))
        );
    }

    #[test]
    fn targets_build_a_tuple_only_after_a_comma() {
        assert_eq!(count("a\n", TargetRule::StarTargets), Some((1, 1)));
        assert_eq!(count("a, b\n", TargetRule::StarTargets), Some((1, 4)));
        assert_eq!(count("*a\n", TargetRule::StarTargets), Some((1, 2)));
        assert_eq!(count("**a\n", TargetRule::StarTargets), None);
        assert_eq!(count("*(*a)\n", TargetRule::StarTargets), None);
    }

    #[test]
    fn star_atom_reads_names_groups_tuples_and_lists() {
        assert_eq!(count("a\n", TargetRule::StarAtom), Some((1, 1)));
        assert_eq!(count("(a)\n", TargetRule::StarAtom), Some((1, 3)));
        assert_eq!(count("()\n", TargetRule::StarAtom), Some((1, 2)));
        assert_eq!(count("[a, (b, c)]\n", TargetRule::StarAtom), Some((1, 11)));
        assert_eq!(count("(a b)\n", TargetRule::StarAtom), None);
        assert_eq!(count("1\n", TargetRule::StarAtom), None);
    }

    fn context(ctx: ExprContext) -> &'static str {
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
            ExprContext::Del => "Del",
        }
    }

    fn labelled(expr: &Expr) -> (&'static str, Option<ExprContext>) {
        if let Expr::Attribute { ctx, .. } = expr {
            return ("Attribute", Some(*ctx));
        }
        if let Expr::Subscript { ctx, .. } = expr {
            return ("Subscript", Some(*ctx));
        }
        if let Expr::Name { ctx, .. } = expr {
            return ("Name", Some(*ctx));
        }
        if let Expr::Tuple { ctx, .. } = expr {
            return ("Tuple", Some(*ctx));
        }
        if let Expr::List { ctx, .. } = expr {
            return ("List", Some(*ctx));
        }
        if let Expr::Call { .. } = expr {
            return ("Call", None);
        }
        ("?", None)
    }

    fn shape(source: &str, rule: TargetRule) -> Option<String> {
        let found = run(source, rule)?;
        let RuleValue::Node(id) = found.value else {
            return None;
        };
        let node = found.tree.nodes.get(usize::try_from(id.0).ok()?)?;
        let NodeKind::Expr(expr) = &node.kind else {
            return None;
        };
        let (label, ctx) = labelled(expr);
        let ctx = ctx.map_or("-", context);
        Some(format!(
            "{label} {ctx} {}..{} end {}",
            node.range.start, node.range.end, found.end
        ))
    }

    #[test]
    fn t_primary_needs_a_lookahead_token_after_it() {
        assert_eq!(
            shape("a.b.c\n", TargetRule::TPrimary),
            Some("Attribute Load 0..3 end 3".into())
        );
        assert_eq!(
            shape("a.b\n", TargetRule::TPrimary),
            Some("Name Load 0..1 end 1".into())
        );
        assert_eq!(shape("a\n", TargetRule::TPrimary), None);
        assert_eq!(
            shape("a[0].b\n", TargetRule::TPrimary),
            Some("Subscript Load 0..4 end 4".into())
        );
        assert_eq!(
            shape("a(1)[2]\n", TargetRule::TPrimary),
            Some("Call - 0..4 end 4".into())
        );
        assert_eq!(
            shape("a(x for x in y).b\n", TargetRule::TPrimary),
            Some("Call - 0..15 end 15".into())
        );
        assert_eq!(
            shape("a()\n", TargetRule::TPrimary),
            Some("Name Load 0..1 end 1".into())
        );
        assert_eq!(shape("1.b\n", TargetRule::TPrimary), None);
        assert_eq!(
            shape("(a).b\n", TargetRule::TPrimary),
            Some("Name Load 1..2 end 3".into())
        );
    }

    #[test]
    fn t_lookahead_reads_one_opening_token() {
        for (source, end) in [("()\n", 1), ("[]\n", 1), (".x\n", 1)] {
            let found = run(source, TargetRule::TLookahead);
            assert!(matches!(
                found.as_ref().map(|m| &m.value),
                Some(RuleValue::Lookahead)
            ));
            assert_eq!(found.map(|m| m.end), Some(end));
        }
        assert!(run(")\n", TargetRule::TLookahead).is_none());
        assert!(run("a\n", TargetRule::TLookahead).is_none());
    }

    #[test]
    fn attribute_and_subscript_targets_end_at_the_last_step() {
        assert_eq!(
            shape("a.b\n", TargetRule::TargetWithStarAtom),
            Some("Attribute Store 0..3 end 3".into())
        );
        assert_eq!(
            shape("a[0]\n", TargetRule::TargetWithStarAtom),
            Some("Subscript Store 0..4 end 4".into())
        );
        assert_eq!(
            shape("a.b[0].c\n", TargetRule::StarTarget),
            Some("Attribute Store 0..8 end 8".into())
        );
        assert_eq!(
            shape(
                "a.b()
",
                TargetRule::TargetWithStarAtom
            ),
            Some("Name Store 0..1 end 1".into())
        );
        assert_eq!(
            shape("a.b(x).c\n", TargetRule::TargetWithStarAtom),
            Some("Attribute Store 0..8 end 8".into())
        );
    }

    #[test]
    fn single_subscript_attribute_target_is_store() {
        assert_eq!(
            shape("a.b\n", TargetRule::SingleSubscriptAttributeTarget),
            Some("Attribute Store 0..3 end 3".into())
        );
        assert_eq!(
            shape("f(x)[1:2]\n", TargetRule::SingleSubscriptAttributeTarget),
            Some("Subscript Store 0..9 end 9".into())
        );
        assert_eq!(
            shape("a\n", TargetRule::SingleSubscriptAttributeTarget),
            None
        );
        assert_eq!(
            shape("a.b.c()\n", TargetRule::SingleSubscriptAttributeTarget),
            None
        );
    }

    #[test]
    fn single_target_takes_names_groups_attributes_and_subscripts() {
        assert_eq!(
            shape("a\n", TargetRule::SingleTarget),
            Some("Name Store 0..1 end 1".into())
        );
        assert_eq!(
            shape("((a))\n", TargetRule::SingleTarget),
            Some("Name Store 2..3 end 5".into())
        );
        assert_eq!(
            shape("(a.b)\n", TargetRule::SingleTarget),
            Some("Attribute Store 1..4 end 5".into())
        );
        assert_eq!(
            shape("a[0]\n", TargetRule::SingleTarget),
            Some("Subscript Store 0..4 end 4".into())
        );
        assert_eq!(shape("(a, b)\n", TargetRule::SingleTarget), None);
        assert_eq!(shape("*a\n", TargetRule::SingleTarget), None);
        assert_eq!(shape("(a\n", TargetRule::SingleTarget), None);
    }

    #[test]
    fn del_targets_are_in_del_context() {
        assert_eq!(
            shape("a\n", TargetRule::DelTarget),
            Some("Name Del 0..1 end 1".into())
        );
        assert_eq!(
            shape("a.b\n", TargetRule::DelTarget),
            Some("Attribute Del 0..3 end 3".into())
        );
        assert_eq!(
            shape("a[0].b[1]\n", TargetRule::DelTarget),
            Some("Subscript Del 0..9 end 9".into())
        );
        assert_eq!(
            shape("(a)\n", TargetRule::DelTarget),
            Some("Name Del 1..2 end 3".into())
        );
        assert_eq!(
            shape("(a, b)\n", TargetRule::DelTarget),
            Some("Tuple Del 0..6 end 6".into())
        );
        assert_eq!(
            shape("()\n", TargetRule::DelTarget),
            Some("Tuple Del 0..2 end 2".into())
        );
        assert_eq!(
            shape("(a,)\n", TargetRule::DelTarget),
            Some("Tuple Del 0..4 end 4".into())
        );
        assert_eq!(
            shape("[a, b.c]\n", TargetRule::DelTarget),
            Some("List Del 0..8 end 8".into())
        );
        assert_eq!(
            shape("[]\n", TargetRule::DelTarget),
            Some("List Del 0..2 end 2".into())
        );
        assert_eq!(
            shape("a()\n", TargetRule::DelTarget),
            Some("Name Del 0..1 end 1".into())
        );
        assert_eq!(shape("*a\n", TargetRule::DelTarget), None);
        assert_eq!(shape("1\n", TargetRule::DelTarget), None);
        assert_eq!(shape("(a, *b)\n", TargetRule::DelTarget), None);
    }

    #[test]
    fn del_t_atom_does_not_read_attributes() {
        assert_eq!(
            shape("a.b\n", TargetRule::DelTAtom),
            Some("Name Del 0..1 end 1".into())
        );
        assert_eq!(
            shape("(a.b)\n", TargetRule::DelTAtom),
            Some("Attribute Del 1..4 end 5".into())
        );
        assert_eq!(
            shape("[(a), [b]]\n", TargetRule::DelTAtom),
            Some("List Del 0..10 end 10".into())
        );
    }

    #[test]
    fn del_targets_take_items_and_a_trailing_comma() {
        assert_eq!(
            count("a, b.c, d[0]\n", TargetRule::DelTargets),
            Some((3, 12))
        );
        assert_eq!(count("a, b,\n", TargetRule::DelTargets), Some((2, 5)));
        assert_eq!(count("a,, b\n", TargetRule::DelTargets), Some((1, 2)));
        assert_eq!(count(", a\n", TargetRule::DelTargets), None);
        assert_eq!(count("a, f()\n", TargetRule::DelTargets), Some((2, 4)));
    }
}
