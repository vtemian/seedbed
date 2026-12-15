#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{PatternRule1, Rule};
    use seedbed_python::{
        Expr, LiteralKind, NodeId, NodeKind, Operator, Pattern, RuleValue, Tree, UnaryOperator,
        tokenize,
    };

    fn run(source: &str, rule: PatternRule1) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::Pattern1(rule))
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn kind_name(kind: LiteralKind) -> &'static str {
        match kind {
            LiteralKind::Int => "int",
            LiteralKind::Float => "float",
            LiteralKind::Complex => "complex",
            LiteralKind::Str => "str",
            LiteralKind::Bytes => "bytes",
            LiteralKind::True => "True",
            LiteralKind::False => "False",
            LiteralKind::None => "None",
            LiteralKind::Ellipsis => "Ellipsis",
        }
    }

    fn operator_name(op: Operator) -> &'static str {
        if matches!(op, Operator::Add) {
            "Add"
        } else if matches!(op, Operator::Sub) {
            "Sub"
        } else {
            "other"
        }
    }

    fn show(tree: &Tree, id: NodeId) -> String {
        let at = usize::try_from(id.0).unwrap_or(usize::MAX);
        let Some(node) = tree.nodes.get(at) else {
            return "?".into();
        };
        let range = format!("@{}..{}", node.range.start, node.range.end);
        if let NodeKind::Pattern(Pattern::MatchValue { value }) = &node.kind {
            return format!("MatchValue{range}({})", show(tree, *value));
        }
        if let NodeKind::Pattern(Pattern::MatchSingleton { value }) = &node.kind {
            return format!(
                "MatchSingleton{range}({} {}..{})",
                kind_name(value.kind),
                value.range.start,
                value.range.end
            );
        }
        if let NodeKind::Expr(Expr::Constant { value, .. }) = &node.kind {
            return format!("Constant{range}({})", kind_name(value.kind));
        }
        if let NodeKind::Expr(Expr::UnaryOp { op, operand }) = &node.kind {
            let name = if matches!(op, UnaryOperator::USub) {
                "USub"
            } else {
                "other"
            };
            return format!("UnaryOp{range}({name} {})", show(tree, *operand));
        }
        if let NodeKind::Expr(Expr::BinOp { left, op, right }) = &node.kind {
            return format!(
                "BinOp{range}({} {} {})",
                show(tree, *left),
                operator_name(*op),
                show(tree, *right)
            );
        }
        format!("other{range}")
    }

    fn one(source: &str, rule: PatternRule1) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        Some((show(&tree, id), end))
    }

    fn shape(source: &str, rule: PatternRule1) -> String {
        one(source, rule).map(|f| f.0).unwrap_or_default()
    }

    fn end(source: &str, rule: PatternRule1) -> Option<usize> {
        one(source, rule).map(|f| f.1)
    }

    #[test]
    fn a_signed_number_is_a_constant_or_a_negated_constant() {
        assert_eq!(
            shape("12\n", PatternRule1::SignedNumber),
            "Constant@0..2(int)"
        );
        assert_eq!(
            shape("-1.5\n", PatternRule1::SignedNumber),
            "UnaryOp@0..4(USub Constant@1..4(float))"
        );
        assert_eq!(
            shape("- 1j\n", PatternRule1::SignedNumber),
            "UnaryOp@0..4(USub Constant@2..4(complex))"
        );
        assert_eq!(end("--1\n", PatternRule1::SignedNumber), None);
        assert_eq!(end("-a\n", PatternRule1::SignedNumber), None);
        assert_eq!(end("+1\n", PatternRule1::SignedNumber), None);
    }

    #[test]
    fn the_real_and_imaginary_rules_read_any_number() {
        assert_eq!(
            shape("1j\n", PatternRule1::RealNumber),
            "Constant@0..2(complex)"
        );
        assert_eq!(
            shape("1\n", PatternRule1::ImaginaryNumber),
            "Constant@0..1(int)"
        );
        assert_eq!(
            shape("-1\n", PatternRule1::SignedRealNumber),
            "UnaryOp@0..2(USub Constant@1..2(int))"
        );
        assert_eq!(
            shape("2\n", PatternRule1::SignedRealNumber),
            "Constant@0..1(int)"
        );
        assert_eq!(end("-\n", PatternRule1::SignedRealNumber), None);
        assert_eq!(end("-x\n", PatternRule1::RealNumber), None);
        assert_eq!(end("x\n", PatternRule1::ImaginaryNumber), None);
    }

    #[test]
    fn a_complex_number_is_a_sum_or_a_difference() {
        assert_eq!(
            shape("1 + 2j\n", PatternRule1::ComplexNumber),
            "BinOp@0..6(Constant@0..1(int) Add Constant@4..6(complex))"
        );
        assert_eq!(
            shape("-1 - 2.5j\n", PatternRule1::ComplexNumber),
            "BinOp@0..9(UnaryOp@0..2(USub Constant@1..2(int)) Sub Constant@5..9(complex))"
        );
        assert_eq!(end("1\n", PatternRule1::ComplexNumber), None);
        assert_eq!(end("1 +\n", PatternRule1::ComplexNumber), None);
        assert_eq!(end("1 + -2j\n", PatternRule1::ComplexNumber), None);
        assert_eq!(end("1 * 2j\n", PatternRule1::ComplexNumber), None);
        assert_eq!(end("a + 2j\n", PatternRule1::ComplexNumber), None);
    }

    #[test]
    fn a_complex_number_does_not_check_which_part_is_real_or_imaginary() {
        assert_eq!(
            shape("1 + 2\n", PatternRule1::ComplexNumber),
            "BinOp@0..5(Constant@0..1(int) Add Constant@4..5(int))"
        );
        assert_eq!(end("1j - 2j\n", PatternRule1::ComplexNumber), Some(7));
    }

    #[test]
    fn a_literal_pattern_matches_a_value_or_a_singleton() {
        assert_eq!(
            shape("1\n", PatternRule1::LiteralPattern),
            "MatchValue@0..1(Constant@0..1(int))"
        );
        assert_eq!(
            shape("-1\n", PatternRule1::LiteralPattern),
            "MatchValue@0..2(UnaryOp@0..2(USub Constant@1..2(int)))"
        );
        assert_eq!(
            shape("1 + 2j\n", PatternRule1::LiteralPattern),
            "MatchValue@0..6(BinOp@0..6(Constant@0..1(int) Add Constant@4..6(complex)))"
        );
        assert_eq!(
            shape("'a' 'b'\n", PatternRule1::LiteralPattern),
            "MatchValue@0..7(Constant@0..7(str))"
        );
        assert_eq!(
            shape("None\n", PatternRule1::LiteralPattern),
            "MatchSingleton@0..4(None 0..4)"
        );
        assert_eq!(
            shape("True\n", PatternRule1::LiteralPattern),
            "MatchSingleton@0..4(True 0..4)"
        );
        assert_eq!(
            shape("False\n", PatternRule1::LiteralPattern),
            "MatchSingleton@0..5(False 0..5)"
        );
    }

    #[test]
    fn a_literal_pattern_stops_before_what_is_not_a_literal() {
        assert_eq!(end("1 | 2\n", PatternRule1::LiteralPattern), Some(1));
        assert_eq!(end("1 + 2j + 3j\n", PatternRule1::LiteralPattern), Some(6));
        assert_eq!(end("1 +\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("1 -\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("x\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("+1\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("-None\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("(1)\n", PatternRule1::LiteralPattern), None);
        assert_eq!(end("\n", PatternRule1::LiteralPattern), None);
    }

    #[test]
    fn a_literal_expression_is_the_value_without_the_match_node() {
        assert_eq!(
            shape("1\n", PatternRule1::LiteralExpr),
            "Constant@0..1(int)"
        );
        assert_eq!(
            shape("-1\n", PatternRule1::LiteralExpr),
            "UnaryOp@0..2(USub Constant@1..2(int))"
        );
        assert_eq!(
            shape("1 - 2j\n", PatternRule1::LiteralExpr),
            "BinOp@0..6(Constant@0..1(int) Sub Constant@4..6(complex))"
        );
        assert_eq!(
            shape("b'a'\n", PatternRule1::LiteralExpr),
            "Constant@0..4(bytes)"
        );
        assert_eq!(
            shape("None\n", PatternRule1::LiteralExpr),
            "Constant@0..4(None)"
        );
        assert_eq!(
            shape("True\n", PatternRule1::LiteralExpr),
            "Constant@0..4(True)"
        );
        assert_eq!(
            shape("False\n", PatternRule1::LiteralExpr),
            "Constant@0..5(False)"
        );
        assert_eq!(end("1 | 2\n", PatternRule1::LiteralExpr), Some(1));
        assert_eq!(end("x\n", PatternRule1::LiteralExpr), None);
        assert_eq!(end("1 +\n", PatternRule1::LiteralExpr), None);
    }
}
