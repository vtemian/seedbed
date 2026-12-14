#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ComprehensionRule, ExpressionRule2, Rule};
    use seedbed_python::{Expr, NodeId, NodeKind, RuleMatch, RuleValue, Tree, tokenize};

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()
    }

    fn clauses() -> Rule {
        Rule::Comprehension(ComprehensionRule::ForIfClauses)
    }

    fn clause() -> Rule {
        Rule::Comprehension(ComprehensionRule::ForIfClause)
    }

    fn listcomp() -> Rule {
        Rule::Expression2(ExpressionRule2::Listcomp)
    }

    fn setcomp() -> Rule {
        Rule::Expression2(ExpressionRule2::Setcomp)
    }

    fn genexp() -> Rule {
        Rule::Expression2(ExpressionRule2::Genexp)
    }

    fn dictcomp() -> Rule {
        Rule::Expression2(ExpressionRule2::Dictcomp)
    }

    fn range(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        node.map_or_else(
            || String::from("?"),
            |node| format!("{}..{}", node.range.start, node.range.end),
        )
    }

    fn list(tree: &Tree, start: u32, len: u32) -> Vec<NodeId> {
        let begin = usize::try_from(start).unwrap_or(0);
        let count = usize::try_from(len).unwrap_or(0);
        tree.lists[begin..begin + count].to_vec()
    }

    fn comprehension(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        let Some(NodeKind::Comprehension(c)) = node.map(|node| &node.kind) else {
            return String::from("?");
        };
        let ifs: Vec<String> = list(tree, c.ifs.start, c.ifs.len)
            .iter()
            .map(|id| range(tree, *id))
            .collect();
        format!(
            "{}{}(t{} i{} [{}])",
            range(tree, id),
            if c.is_async == 1 { " async" } else { "" },
            range(tree, c.target),
            range(tree, c.iter),
            ifs.join(",")
        )
    }

    fn comprehensions(tree: &Tree, ids: &[NodeId]) -> String {
        let all: Vec<String> = ids.iter().map(|id| comprehension(tree, *id)).collect();
        all.join(" ")
    }

    fn shape(source: &str, rule: Rule, end: usize, expected: &str) {
        let Some(found) = run(source, rule) else {
            panic!("{source:?} did not match");
        };
        let text = match &found.value {
            RuleValue::Nodes(ids) => comprehensions(&found.tree, ids),
            RuleValue::Node(id) => node_shape(&found.tree, *id),
            RuleValue::Comparison(..)
            | RuleValue::Arguments(..)
            | RuleValue::Pair(..)
            | RuleValue::Pairs(..)
            | RuleValue::Parameter(..)
            | RuleValue::SlashDefaults(..)
            | RuleValue::StarParameters(..) => panic!("{source:?} gave no nodes"),
        };
        assert_eq!(text, expected, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn node_shape(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        let Some(NodeKind::Expr(expr)) = node.map(|node| &node.kind) else {
            return comprehension(tree, id);
        };
        let at = range(tree, id);
        if let Expr::ListComp { elt, generators } = expr {
            return generated("List", tree, &at, *elt, *generators);
        }
        if let Expr::SetComp { elt, generators } = expr {
            return generated("Set", tree, &at, *elt, *generators);
        }
        if let Expr::GeneratorExp { elt, generators } = expr {
            return generated("Gen", tree, &at, *elt, *generators);
        }
        if let Expr::DictComp {
            key,
            value,
            generators,
        } = expr
        {
            let all = list(tree, generators.start, generators.len);
            return format!(
                "Dict {at} k{} v{} {}",
                range(tree, *key),
                range(tree, *value),
                comprehensions(tree, &all)
            );
        }
        String::from("?")
    }

    fn generated(
        name: &str,
        tree: &Tree,
        at: &str,
        elt: NodeId,
        generators: seedbed_python::NodeList,
    ) -> String {
        let all = list(tree, generators.start, generators.len);
        format!(
            "{name} {at} e{} {}",
            range(tree, elt),
            comprehensions(tree, &all)
        )
    }

    fn refuses(rule: Rule, source: &str) {
        assert!(run(source, rule).is_none(), "{source:?}");
    }

    #[test]
    fn refuse_malformed_input() {
        refuses(clause(), "for x in\n");
        refuses(clause(), "for in y\n");
        refuses(clause(), "async x in y\n");
        refuses(clauses(), "for\n");
        refuses(clauses(), "x\n");
        refuses(listcomp(), "[for x in y]\n");
        refuses(listcomp(), "[x]\n");
        refuses(listcomp(), "[x for x in y\n");
        refuses(setcomp(), "{x for x in y\n");
        refuses(setcomp(), "{x}\n");
        refuses(genexp(), "(x for x y)\n");
        refuses(genexp(), "(x)\n");
        refuses(dictcomp(), "{**a for a in b}\n");
        refuses(dictcomp(), "{a: for x in y}\n");
        refuses(dictcomp(), "{a: b}\n");
    }

    #[test]
    #[ignore = "star_targets is a stub"]
    fn clause_reads_target_iterable_and_conditions() {
        shape("for x in y\n", clause(), 10, "0..10(t4..5 i9..10 [])");
        shape(
            "for x in y if a if b\n",
            clause(),
            20,
            "0..20(t4..5 i9..10 [14..15,19..20])",
        );
        shape(
            "async for x in a or b\n",
            clause(),
            21,
            "0..21 async(t10..11 i15..21 [])",
        );
        shape("for x in y if\n", clause(), 10, "0..10(t4..5 i9..10 [])");
    }

    #[test]
    #[ignore = "star_targets is a stub"]
    fn clauses_repeat() {
        shape(
            "for x in a for y in b async for z in c\n",
            clauses(),
            38,
            "0..10(t4..5 i9..10 []) 11..21(t15..16 i20..21 []) 22..38 async(t32..33 i37..38 [])",
        );
    }

    #[test]
    #[ignore = "star_targets is a stub"]
    fn comprehension_brackets() {
        shape(
            "[x for x in y] z\n",
            listcomp(),
            14,
            "List 0..14 e1..2 3..13(t7..8 i12..13 [])",
        );
        shape(
            "{x for x in y}\n",
            setcomp(),
            14,
            "Set 0..14 e1..2 3..13(t7..8 i12..13 [])",
        );
        shape(
            "(x for x in y)\n",
            genexp(),
            14,
            "Gen 0..14 e1..2 3..13(t7..8 i12..13 [])",
        );
        shape(
            "{k: v for k in d}\n",
            dictcomp(),
            17,
            "Dict 0..17 k1..2 v4..5 6..16(t10..11 i15..16 [])",
        );
    }

    #[test]
    #[ignore = "star_targets is a stub"]
    fn elements_are_named_expressions_or_walrus_free_expressions() {
        shape(
            "[y := x for x in z]\n",
            listcomp(),
            19,
            "List 0..19 e1..7 8..18(t12..13 i17..18 [])",
        );
        shape(
            "(y := x for x in z)\n",
            genexp(),
            19,
            "Gen 0..19 e1..7 8..18(t12..13 i17..18 [])",
        );
        refuses(genexp(), "(*x for x in z)\n");
    }
}
