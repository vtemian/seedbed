#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ParameterRule, Rule};
    use seedbed_python::{
        NameDefaultPair, NodeId, NodeKind, NodeList, RuleMatch, RuleValue, Tree, tokenize,
    };

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        let wrapped = format!("({source})");
        let tokens = tokenize(wrapped.as_bytes()).ok()?;
        seedbed_python::parse_rule(wrapped.as_bytes(), tokens.get(1..)?, rule)
            .ok()
            .flatten()
    }

    fn parameter(rule: ParameterRule) -> Rule {
        Rule::Parameter(rule)
    }

    fn range(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        node.map_or_else(
            || String::from("?"),
            |node| format!("{}..{}", node.range.start - 1, node.range.end - 1),
        )
    }

    fn optional_range(tree: &Tree, id: Option<NodeId>) -> String {
        id.map_or_else(|| String::from("-"), |id| range(tree, id))
    }

    fn items(tree: &Tree, list: NodeList) -> Vec<NodeId> {
        let begin = usize::try_from(list.start).unwrap_or(0);
        let count = usize::try_from(list.len).unwrap_or(0);
        tree.lists[begin..begin + count].to_vec()
    }

    fn joined(tree: &Tree, ids: &[NodeId]) -> String {
        let parts: Vec<String> = ids.iter().map(|id| range(tree, *id)).collect();
        parts.join(",")
    }

    fn pairs(tree: &Tree, pairs: &[NameDefaultPair]) -> String {
        let parts: Vec<String> = pairs
            .iter()
            .map(|pair| {
                format!(
                    "{}={}",
                    range(tree, pair.arg),
                    optional_range(tree, pair.value)
                )
            })
            .collect();
        parts.join(",")
    }

    fn arguments(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        let Some(NodeKind::Arguments(a)) = node.map(|node| &node.kind) else {
            return String::from("?");
        };
        let begin = usize::try_from(a.kw_defaults.start).unwrap_or(0);
        let count = usize::try_from(a.kw_defaults.len).unwrap_or(0);
        let kw_defaults: Vec<String> = tree.optional_lists[begin..begin + count]
            .iter()
            .map(|id| optional_range(tree, *id))
            .collect();
        format!(
            "{} posonly=[{}] args=[{}] vararg={} kwonly=[{}] kw_defaults=[{}] kwarg={} defaults=[{}]",
            range(tree, id),
            joined(tree, &items(tree, a.posonlyargs)),
            joined(tree, &items(tree, a.args)),
            optional_range(tree, a.vararg),
            joined(tree, &items(tree, a.kwonlyargs)),
            kw_defaults.join(","),
            optional_range(tree, a.kwarg),
            joined(tree, &items(tree, a.defaults)),
        )
    }

    fn node_text(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        match node.map(|node| &node.kind) {
            Some(NodeKind::Arguments(_)) => arguments(tree, id),
            _ => range(tree, id),
        }
    }

    fn shape(rule: Rule, source: &str, end: usize, expected: &str) {
        let Some(found) = run(source, rule) else {
            panic!("{source:?} did not match");
        };
        let text = match &found.value {
            RuleValue::Node(id) => node_text(&found.tree, *id),
            RuleValue::Nodes(ids) => joined(&found.tree, ids),
            RuleValue::Parameter(pair) => pairs(&found.tree, core::slice::from_ref(pair)),
            RuleValue::SlashDefaults(slash) => format!(
                "[{}] [{}]",
                joined(&found.tree, &slash.plain_names),
                pairs(&found.tree, &slash.names_with_defaults)
            ),
            RuleValue::StarParameters(star) => format!(
                "{} [{}] {}",
                optional_range(&found.tree, star.vararg),
                pairs(&found.tree, &star.kwonlyargs),
                optional_range(&found.tree, star.kwarg)
            ),
            RuleValue::Comparison(..)
            | RuleValue::Arguments(..)
            | RuleValue::Pair(..)
            | RuleValue::Pairs(..)
            | RuleValue::Lookahead
            | RuleValue::Operator(_) => panic!("{source:?} gave no parameter value"),
        };
        assert_eq!(text, expected, "{source:?}");
        assert_eq!(found.end - 1, end, "{source:?}");
    }

    fn refused(rule: Rule, source: &str) {
        assert!(run(source, rule).is_none(), "{source:?} matched");
    }

    #[test]
    fn params_build_every_part() {
        shape(
            parameter(ParameterRule::Params),
            "a, /, b=1, *c, d, e=2, **f",
            26,
            "0..26 posonly=[0..1] args=[6..7] vararg=12..13 kwonly=[15..16,18..19] kw_defaults=[-,20..21] kwarg=25..26 defaults=[8..9]",
        );
        shape(
            parameter(ParameterRule::Params),
            "a: int = 1, *args: *Ts, k: str, **kw: int",
            41,
            "0..41 posonly=[] args=[0..6] vararg=13..22 kwonly=[24..30] kw_defaults=[-] kwarg=34..41 defaults=[9..10]",
        );
    }

    #[test]
    fn ordinary_parameters_share_their_prefix() {
        let rule = parameter(ParameterRule::Parameters);
        let Some(found) = run("a, b: T, c,", rule) else {
            panic!("expected parameters");
        };
        let args = found
            .tree
            .nodes
            .iter()
            .filter(|node| matches!(node.kind, NodeKind::Arg(_)))
            .count();
        assert_eq!(args, 3);
        shape(
            rule,
            "a, b=1/2, *, c",
            14,
            "0..14 posonly=[] args=[0..1,3..4] vararg=- kwonly=[13..14] kw_defaults=[-] kwarg=- defaults=[5..8]",
        );
    }

    #[test]
    fn parameters_alternatives() {
        let rule = parameter(ParameterRule::Parameters);
        shape(
            rule,
            "a, /, b: int",
            12,
            "0..12 posonly=[0..1] args=[6..12] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[]",
        );
        shape(
            rule,
            "a=1, /, b=2",
            11,
            "0..11 posonly=[0..1] args=[8..9] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[2..3,10..11]",
        );
        shape(
            rule,
            "a, b=1,",
            7,
            "0..7 posonly=[] args=[0..1,3..4] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[5..6]",
        );
        shape(
            rule,
            "a=1, *b",
            7,
            "0..7 posonly=[] args=[0..1] vararg=6..7 kwonly=[] kw_defaults=[] kwarg=- defaults=[2..3]",
        );
        shape(
            rule,
            "**k",
            3,
            "0..3 posonly=[] args=[] vararg=- kwonly=[] kw_defaults=[] kwarg=2..3 defaults=[]",
        );
        shape(
            rule,
            "*a: *b, c",
            9,
            "0..9 posonly=[] args=[] vararg=1..6 kwonly=[8..9] kw_defaults=[-] kwarg=- defaults=[]",
        );
        refused(rule, "/)");
        shape(
            rule,
            "a: 0",
            4,
            "0..4 posonly=[] args=[0..4] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[]",
        );
    }

    #[test]
    fn slash_rules() {
        shape(
            parameter(ParameterRule::SlashNoDefault),
            "a, b: int, /, c",
            13,
            "0..1,3..9",
        );
        shape(parameter(ParameterRule::SlashNoDefault), "a, /", 4, "0..1");
        refused(parameter(ParameterRule::SlashNoDefault), "a, /x");
        refused(parameter(ParameterRule::SlashNoDefault), "/, a");
        shape(
            parameter(ParameterRule::SlashWithDefault),
            "a, b=1, /, c=2",
            10,
            "[0..1] [3..4=5..6]",
        );
        refused(parameter(ParameterRule::SlashWithDefault), "a, /, b=1)");
    }

    #[test]
    fn star_rules() {
        let rule = parameter(ParameterRule::StarEtc);
        shape(rule, "*, a, b=1, **k", 14, "- [3..4=-,6..7=8..9] 13..14");
        shape(rule, "*a, b, **k", 10, "1..2 [4..5=-] 9..10");
        shape(rule, "*a: int, b", 10, "1..7 [9..10=-] -");
        shape(rule, "*a: *b", 6, "1..6 [] -");
        shape(rule, "**k", 3, "- [] 2..3");
        refused(rule, "*)");
        refused(rule, "*, **k)");
        shape(rule, "*a, *b", 3, "1..2 [] -");
        shape(parameter(ParameterRule::Kwds), "**k,", 4, "2..3");
        shape(parameter(ParameterRule::Kwds), "**k: int", 8, "2..8");
        refused(parameter(ParameterRule::Kwds), "**");
        refused(parameter(ParameterRule::Kwds), "**k: *b)");
    }

    #[test]
    fn single_parameters() {
        shape(
            parameter(ParameterRule::ParamWithDefault),
            "a: int = 1, b",
            11,
            "0..6=9..10",
        );
        refused(parameter(ParameterRule::ParamWithDefault), "a, b");
        shape(
            parameter(ParameterRule::ParamMaybeDefault),
            "a, b",
            2,
            "0..1=-",
        );
        shape(
            parameter(ParameterRule::ParamMaybeDefault),
            "a=1",
            3,
            "0..1=2..3",
        );
        shape(parameter(ParameterRule::ParamNoDefault), "a", 1, "0..1");
        shape(
            parameter(ParameterRule::ParamNoDefault),
            "a: int,",
            7,
            "0..6",
        );
        refused(parameter(ParameterRule::ParamNoDefault), "a b");
        refused(parameter(ParameterRule::ParamNoDefault), "a: *b)");
        shape(
            parameter(ParameterRule::ParamNoDefaultStarAnnotation),
            "a: *b,",
            6,
            "0..5",
        );
        shape(
            parameter(ParameterRule::ParamNoDefaultStarAnnotation),
            "a: b",
            4,
            "0..4",
        );
        refused(parameter(ParameterRule::ParamNoDefaultStarAnnotation), "a");
        shape(parameter(ParameterRule::Param), "match", 5, "0..5");
        shape(parameter(ParameterRule::Param), "a: int", 6, "0..6");
        shape(parameter(ParameterRule::Param), "a:", 1, "0..1");
        shape(
            parameter(ParameterRule::ParamStarAnnotation),
            "a: *b",
            5,
            "0..5",
        );
        refused(parameter(ParameterRule::ParamStarAnnotation), "a");
        refused(parameter(ParameterRule::Param), "1");
        refused(parameter(ParameterRule::Param), "if");
    }

    #[test]
    fn annotations() {
        let rule = parameter(ParameterRule::Annotation);
        shape(rule, ": a if b else c", 15, "2..15");
        refused(rule, "a");
        refused(rule, ":");
        refused(rule, ": *a");
        let rule = parameter(ParameterRule::StarAnnotation);
        shape(rule, ": *a", 4, "2..4");
        shape(rule, ": a, b", 3, "2..3");
        refused(rule, "a");
        refused(rule, ":");
    }

    #[test]
    fn default_reads_an_expression() {
        let rule = Rule::Parameter(ParameterRule::Default);
        let Some(found) = run("=1 if x else 2", rule) else {
            panic!("default did not match");
        };
        assert_eq!(found.end - 1, 14);
        refused(rule, "1");
        refused(rule, "=");
    }
}
