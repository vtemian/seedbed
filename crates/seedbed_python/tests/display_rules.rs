#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{DisplayRule, ExpressionRule2, Rule};
    use seedbed_python::{
        Expr, ExprContext, NodeId, NodeKind, RuleMatch, RuleValue, Tree, tokenize,
    };

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()
    }

    fn context(ctx: ExprContext) -> &'static str {
        match ctx {
            ExprContext::Load => "Load",
            ExprContext::Store => "Store",
            ExprContext::Del => "Del",
        }
    }

    fn items(tree: &Tree, start: u32, len: u32) -> String {
        let begin = usize::try_from(start).unwrap_or(0);
        let count = usize::try_from(len).unwrap_or(0);
        let ids = tree.lists.get(begin..begin + count).unwrap_or(&[]);
        let labels: Vec<String> = ids.iter().map(|id| label(tree, *id)).collect();
        labels.join(",")
    }

    fn optional(tree: &Tree, id: Option<NodeId>) -> String {
        id.map_or_else(|| String::from("_"), |id| label(tree, id))
    }

    fn label(tree: &Tree, id: NodeId) -> String {
        let Some(node) = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i)) else {
            return String::from("?");
        };
        let NodeKind::Expr(expr) = &node.kind else {
            return String::from("?");
        };
        let span = format!("{}..{}", node.range.start, node.range.end);
        match expr {
            Expr::Name { .. } => format!("Name@{span}"),
            Expr::NamedExpr { .. } => format!("NamedExpr@{span}"),
            Expr::Starred { value, ctx } => {
                format!("Starred@{span}({},{})", label(tree, *value), context(*ctx))
            }
            Expr::Tuple { elts, ctx } => format!(
                "Tuple@{span}({})[{}]",
                context(*ctx),
                items(tree, elts.start, elts.len)
            ),
            Expr::List { elts, ctx } => format!(
                "List@{span}({})[{}]",
                context(*ctx),
                items(tree, elts.start, elts.len)
            ),
            Expr::Set { elts } => format!("Set@{span}[{}]", items(tree, elts.start, elts.len)),
            Expr::Slice { lower, upper, step } => format!(
                "Slice@{span}[{},{},{}]",
                optional(tree, *lower),
                optional(tree, *upper),
                optional(tree, *step)
            ),
            Expr::Constant { .. } => format!("Constant@{span}"),
            Expr::BoolOp { .. }
            | Expr::BinOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Dict { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. } => format!("Other@{span}"),
        }
    }

    fn expect(rule: Rule, source: &str, expected: &str, end: usize) {
        let found = run(source, rule);
        let Some(found) = found else {
            panic!("{source:?} did not match");
        };
        let RuleValue::Node(id) = &found.value else {
            panic!("{source:?} gave no node");
        };
        assert_eq!(label(&found.tree, *id), expected, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn refuses(rule: Rule, source: &str) {
        assert!(run(source, rule).is_none(), "{source:?}");
    }

    fn tuple() -> Rule {
        Rule::Expression2(ExpressionRule2::Tuple)
    }

    fn list() -> Rule {
        Rule::Expression2(ExpressionRule2::List)
    }

    fn set() -> Rule {
        Rule::Expression2(ExpressionRule2::Set)
    }

    fn slices() -> Rule {
        Rule::Expression2(ExpressionRule2::Slices)
    }

    fn slice() -> Rule {
        Rule::Display(DisplayRule::SliceRule)
    }

    #[test]
    fn tuple_matches_empty_single_and_many() {
        expect(tuple(), "()\n", "Tuple@0..2(Load)[]", 2);
        expect(tuple(), "(a,)\n", "Tuple@0..4(Load)[Name@1..2]", 4);
        expect(
            tuple(),
            "(a, b)\n",
            "Tuple@0..6(Load)[Name@1..2,Name@4..5]",
            6,
        );
        expect(
            tuple(),
            "(a, b,)\n",
            "Tuple@0..7(Load)[Name@1..2,Name@4..5]",
            7,
        );
        expect(
            tuple(),
            "(*a, b)\n",
            "Tuple@0..7(Load)[Starred@1..3(Name@2..3,Load),Name@5..6]",
            7,
        );
    }

    #[test]
    fn tuple_nests_and_stops_after_the_closing_parenthesis() {
        expect(
            tuple(),
            "((a,), ()) b\n",
            "Tuple@0..10(Load)[Tuple@1..5(Load)[Name@2..3],Tuple@7..9(Load)[]]",
            10,
        );
        expect(
            tuple(),
            "(x := 1, 2)\n",
            "Tuple@0..11(Load)[NamedExpr@1..7,Constant@9..10]",
            11,
        );
    }

    #[test]
    fn tuple_refuses_a_group_and_malformed_input() {
        refuses(tuple(), "(a)\n");
        refuses(tuple(), "(a b)\n");
        refuses(tuple(), "(,)\n");
        refuses(tuple(), "(a,,)\n");
        refuses(tuple(), "(a,\n");
        refuses(tuple(), "[a,]\n");
        refuses(tuple(), "a,\n");
    }

    #[test]
    fn list_matches_empty_and_items() {
        expect(list(), "[]\n", "List@0..2(Load)[]", 2);
        expect(list(), "[a]\n", "List@0..3(Load)[Name@1..2]", 3);
        expect(
            list(),
            "[a, *b]\n",
            "List@0..7(Load)[Name@1..2,Starred@4..6(Name@5..6,Load)]",
            7,
        );
        expect(
            list(),
            "[a, b,]\n",
            "List@0..7(Load)[Name@1..2,Name@4..5]",
            7,
        );
        expect(
            list(),
            "[[a], []]\n",
            "List@0..9(Load)[List@1..4(Load)[Name@2..3],List@6..8(Load)[]]",
            9,
        );
    }

    #[test]
    fn list_refuses_malformed_input() {
        refuses(list(), "[,]\n");
        refuses(list(), "[a,,]\n");
        refuses(list(), "[a\n");
        refuses(list(), "(a,)\n");
    }

    #[test]
    fn set_needs_at_least_one_element() {
        expect(set(), "{a}\n", "Set@0..3[Name@1..2]", 3);
        expect(
            set(),
            "{a, *b}\n",
            "Set@0..7[Name@1..2,Starred@4..6(Name@5..6,Load)]",
            7,
        );
        expect(set(), "{a, b,}\n", "Set@0..7[Name@1..2,Name@4..5]", 7);
        refuses(set(), "{}\n");
        refuses(set(), "{,}\n");
        refuses(set(), "{a b}\n");
        refuses(set(), "{a\n");
    }

    #[test]
    fn slice_matches_ranges_and_named_expressions() {
        expect(slice(), "a\n", "Name@0..1", 1);
        expect(slice(), "x := 1\n", "NamedExpr@0..6", 6);
        expect(slice(), ":\n", "Slice@0..1[_,_,_]", 1);
        expect(
            slice(),
            "1:2\n",
            "Slice@0..3[Constant@0..1,Constant@2..3,_]",
            3,
        );
        expect(slice(), "1:\n", "Slice@0..2[Constant@0..1,_,_]", 2);
        expect(slice(), ":2\n", "Slice@0..2[_,Constant@1..2,_]", 2);
        expect(slice(), "::\n", "Slice@0..2[_,_,_]", 2);
        expect(slice(), "::3\n", "Slice@0..3[_,_,Constant@2..3]", 3);
        expect(
            slice(),
            "a:b:c\n",
            "Slice@0..5[Name@0..1,Name@2..3,Name@4..5]",
            5,
        );
        expect(slice(), "a:b:\n", "Slice@0..4[Name@0..1,Name@2..3,_]", 4);
        expect(
            slice(),
            "1:2:3:4\n",
            "Slice@0..5[Constant@0..1,Constant@2..3,Constant@4..5]",
            5,
        );
    }

    #[test]
    fn slice_refuses_what_is_not_an_expression() {
        refuses(slice(), "]\n");
        refuses(slice(), ",\n");
        refuses(slice(), "*a\n");
    }

    #[test]
    fn slices_matches_one_slice_without_a_tuple() {
        expect(slices(), "1\n", "Constant@0..1", 1);
        expect(
            slices(),
            "1:2\n",
            "Slice@0..3[Constant@0..1,Constant@2..3,_]",
            3,
        );
        expect(slices(), "x := 1\n", "NamedExpr@0..6", 6);
    }

    #[test]
    fn slices_builds_a_load_tuple_from_a_comma() {
        expect(slices(), "a,\n", "Tuple@0..2(Load)[Name@0..1]", 2);
        expect(
            slices(),
            "a, b\n",
            "Tuple@0..4(Load)[Name@0..1,Name@3..4]",
            4,
        );
        expect(
            slices(),
            "a, b,\n",
            "Tuple@0..5(Load)[Name@0..1,Name@3..4]",
            5,
        );
        expect(
            slices(),
            "1:2, ::3\n",
            "Tuple@0..8(Load)[Slice@0..3[Constant@0..1,Constant@2..3,_],Slice@5..8[_,_,Constant@7..8]]",
            8,
        );
        expect(
            slices(),
            ":, :\n",
            "Tuple@0..4(Load)[Slice@0..1[_,_,_],Slice@3..4[_,_,_]]",
            4,
        );
    }

    #[test]
    fn slices_refuses_malformed_input() {
        refuses(slices(), "]\n");
        refuses(slices(), ",\n");
        refuses(slices(), ", a\n");
    }
}
