#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ExpressionRule1, Rule};
    use seedbed_python::{CmpOperator, Expr, NodeKind, RuleMatch, RuleValue, tokenize};

    fn run(source: &str, rule: ExpressionRule1) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Expression1(rule))
            .ok()
            .flatten()
    }

    fn operator_name(op: CmpOperator) -> &'static str {
        match op {
            CmpOperator::Eq => "Eq",
            CmpOperator::NotEq => "NotEq",
            CmpOperator::Lt => "Lt",
            CmpOperator::LtE => "LtE",
            CmpOperator::Gt => "Gt",
            CmpOperator::GtE => "GtE",
            CmpOperator::Is => "Is",
            CmpOperator::IsNot => "IsNot",
            CmpOperator::In => "In",
            CmpOperator::NotIn => "NotIn",
        }
    }

    fn pair(source: &str, rule: ExpressionRule1) -> Option<(&'static str, usize, bool)> {
        let found = run(source, rule)?;
        let RuleValue::Comparison(op, operand) = &found.value else {
            return None;
        };
        let node = found.tree.nodes.get(usize::try_from(operand.0).ok()?)?;
        let is_name = matches!(node.kind, NodeKind::Expr(Expr::Name { .. }));
        Some((operator_name(*op), found.end, is_name))
    }

    #[test]
    fn each_operator_matches_with_its_operand() {
        let cases = [
            ("== b\n", ExpressionRule1::EqBitwiseOr, "Eq", 4),
            ("!= b\n", ExpressionRule1::NoteqBitwiseOr, "NotEq", 4),
            ("<= b\n", ExpressionRule1::LteBitwiseOr, "LtE", 4),
            ("< b\n", ExpressionRule1::LtBitwiseOr, "Lt", 3),
            (">= b\n", ExpressionRule1::GteBitwiseOr, "GtE", 4),
            ("> b\n", ExpressionRule1::GtBitwiseOr, "Gt", 3),
            ("not in b\n", ExpressionRule1::NotinBitwiseOr, "NotIn", 8),
            ("in b\n", ExpressionRule1::InBitwiseOr, "In", 4),
            ("is not b\n", ExpressionRule1::IsnotBitwiseOr, "IsNot", 8),
            ("is b\n", ExpressionRule1::IsBitwiseOr, "Is", 4),
        ];
        for (source, rule, name, end) in cases {
            assert_eq!(pair(source, rule), Some((name, end, true)), "{source:?}");
        }
    }

    #[test]
    fn the_operand_is_a_bitwise_or_expression() {
        let found = run("< b | c + d\n", ExpressionRule1::LtBitwiseOr).unwrap();
        assert_eq!(found.end, 11);
        let found = run("< b < c\n", ExpressionRule1::LtBitwiseOr).unwrap();
        assert_eq!(found.end, 3);
    }

    #[test]
    fn a_wrong_operator_does_not_match() {
        let cases = [
            ("= b\n", ExpressionRule1::EqBitwiseOr),
            ("== b\n", ExpressionRule1::NoteqBitwiseOr),
            ("< b\n", ExpressionRule1::LteBitwiseOr),
            ("<= b\n", ExpressionRule1::LtBitwiseOr),
            ("> b\n", ExpressionRule1::GteBitwiseOr),
            (">= b\n", ExpressionRule1::GtBitwiseOr),
            ("in b\n", ExpressionRule1::NotinBitwiseOr),
            ("is b\n", ExpressionRule1::InBitwiseOr),
            ("is b\n", ExpressionRule1::IsnotBitwiseOr),
            ("in b\n", ExpressionRule1::IsBitwiseOr),
            ("<> b\n", ExpressionRule1::NoteqBitwiseOr),
        ];
        for (source, rule) in cases {
            assert!(run(source, rule).is_none(), "{source:?}");
        }
    }

    #[test]
    fn two_token_operators_need_both_tokens() {
        assert!(run("not b\n", ExpressionRule1::NotinBitwiseOr).is_none());
        assert!(run("not\n", ExpressionRule1::NotinBitwiseOr).is_none());
        assert!(run("is not\n", ExpressionRule1::IsnotBitwiseOr).is_none());
        assert!(run("is\n", ExpressionRule1::IsnotBitwiseOr).is_none());
    }

    #[test]
    fn is_does_not_take_a_not_expression() {
        assert!(run("is not b\n", ExpressionRule1::IsBitwiseOr).is_none());
    }

    #[test]
    fn a_missing_or_invalid_operand_does_not_match() {
        assert!(run("==\n", ExpressionRule1::EqBitwiseOr).is_none());
        assert!(run("== )\n", ExpressionRule1::EqBitwiseOr).is_none());
        assert!(run("in not b\n", ExpressionRule1::InBitwiseOr).is_none());
        assert!(run("not in\n", ExpressionRule1::NotinBitwiseOr).is_none());
    }
}
