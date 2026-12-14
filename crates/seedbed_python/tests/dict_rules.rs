#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{DisplayRule, ExpressionRule2, Rule};
    use seedbed_python::{Expr, NodeId, NodeKind, RuleMatch, RuleValue, Tree, tokenize};

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()
    }

    fn dict() -> Rule {
        Rule::Expression2(ExpressionRule2::Dict)
    }

    fn pairs() -> Rule {
        Rule::Display(DisplayRule::DoubleStarredKvpairs)
    }

    fn pair() -> Rule {
        Rule::Display(DisplayRule::DoubleStarredKvpair)
    }

    fn kvpair() -> Rule {
        Rule::Display(DisplayRule::Kvpair)
    }

    fn span(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        node.map_or_else(
            || String::from("?"),
            |node| format!("{}..{}", node.range.start, node.range.end),
        )
    }

    fn key(tree: &Tree, id: Option<NodeId>) -> String {
        id.map_or_else(|| String::from("_"), |id| span(tree, id))
    }

    fn joined(tree: &Tree, keys: &[Option<NodeId>], values: &[NodeId]) -> String {
        let pairs: Vec<String> = keys
            .iter()
            .zip(values)
            .map(|(k, v)| format!("{}:{}", key(tree, *k), span(tree, *v)))
            .collect();
        pairs.join(",")
    }

    fn dict_shape(source: &str, end: usize, shape: &str) {
        let Some(found) = run(source, dict()) else {
            panic!("{source:?} did not match");
        };
        let RuleValue::Node(id) = &found.value else {
            panic!("{source:?} gave no node");
        };
        let Some(node) = usize::try_from(id.0)
            .ok()
            .and_then(|i| found.tree.nodes.get(i))
        else {
            panic!("{source:?} has no root");
        };
        let NodeKind::Expr(Expr::Dict { keys, values }) = &node.kind else {
            panic!("{source:?} is not a Dict");
        };
        let begin = usize::try_from(keys.start).unwrap_or(0);
        let count = usize::try_from(keys.len).unwrap_or(0);
        let key_ids = &found.tree.optional_lists[begin..begin + count];
        let begin = usize::try_from(values.start).unwrap_or(0);
        let count = usize::try_from(values.len).unwrap_or(0);
        let value_ids = &found.tree.lists[begin..begin + count];
        let text = format!(
            "{}..{}[{}]",
            node.range.start,
            node.range.end,
            joined(&found.tree, key_ids, value_ids)
        );
        assert_eq!(text, shape, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn pairs_shape(rule: Rule, source: &str, end: usize, shape: &str) {
        let Some(found) = run(source, rule) else {
            panic!("{source:?} did not match");
        };
        let text = match &found.value {
            RuleValue::Pairs(keys, values) => joined(&found.tree, keys, values),
            RuleValue::Pair(k, v) => joined(&found.tree, &[*k], &[*v]),
            RuleValue::Node(_)
            | RuleValue::Nodes(_)
            | RuleValue::Comparison(..)
            | RuleValue::Arguments(..)
            | RuleValue::Parameter(..)
            | RuleValue::SlashDefaults(..)
            | RuleValue::StarParameters(..)
            | RuleValue::Lookahead
            | RuleValue::Operator(_) => panic!("{source:?} gave no pairs"),
        };
        assert_eq!(text, shape, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn refuses(rule: Rule, source: &str) {
        assert!(run(source, rule).is_none(), "{source:?}");
    }

    #[test]
    fn dict_matches_empty_pairs_and_unpacking() {
        dict_shape("{}\n", 2, "0..2[]");
        dict_shape("{1: 2}\n", 6, "0..6[1..2:4..5]");
        dict_shape("{1: 2,}\n", 7, "0..7[1..2:4..5]");
        dict_shape("{**a}\n", 5, "0..5[_:3..4]");
        dict_shape(
            "{**a, 1: 2, **b}\n",
            16,
            "0..16[_:3..4,6..7:9..10,_:14..15]",
        );
    }

    #[test]
    fn dict_nests_and_stops_after_the_closing_brace() {
        dict_shape("{1: {2: 3}} x\n", 11, "0..11[1..2:4..10]");
        dict_shape("{a: b, c: d}\n", 12, "0..12[1..2:4..5,7..8:10..11]");
    }

    #[test]
    fn dict_refuses_malformed_input() {
        refuses(dict(), "{1:}\n");
        refuses(dict(), "{:1}\n");
        refuses(dict(), "{**}\n");
        refuses(dict(), "{1: 2 3: 4}\n");
        refuses(dict(), "{**a: 1}\n");
        refuses(dict(), "{1: 2, , }\n");
        refuses(dict(), "{,}\n");
        refuses(dict(), "{1: 2\n");
        refuses(dict(), "{a}\n");
        refuses(dict(), "[1: 2]\n");
    }

    #[test]
    fn pairs_gather_with_an_optional_trailing_comma() {
        pairs_shape(pairs(), "a: b\n", 4, "0..1:3..4");
        pairs_shape(pairs(), "a: b,\n", 5, "0..1:3..4");
        pairs_shape(
            pairs(),
            "a: b, **c, d: e\n",
            15,
            "0..1:3..4,_:8..9,11..12:14..15",
        );
        pairs_shape(pairs(), "a: b, ,\n", 5, "0..1:3..4");
        refuses(pairs(), ", a: b\n");
        refuses(pairs(), "a\n");
    }

    #[test]
    fn pair_has_no_key_after_double_star() {
        pair_checks();
    }

    fn pair_checks() {
        pairs_shape(pair(), "**a\n", 3, "_:2..3");
        pairs_shape(pair(), "**a | b\n", 7, "_:2..7");
        pairs_shape(pair(), "a: b\n", 4, "0..1:3..4");
        refuses(pair(), "**\n");
        refuses(pair(), "*a: b\n");
        refuses(pair(), "a\n");
    }

    #[test]
    fn kvpair_needs_a_colon_and_a_value() {
        pairs_shape(kvpair(), "a: b\n", 4, "0..1:3..4");
        pairs_shape(kvpair(), "a if b else c: d\n", 16, "0..13:15..16");
        refuses(kvpair(), "a:\n");
        refuses(kvpair(), ": b\n");
        refuses(kvpair(), "**a\n");
    }
}
