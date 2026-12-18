#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ExpressionRule2, LambdaRule, ParameterRule, Rule};
    use seedbed_python::{
        Expr, NameDefaultPair, NodeId, NodeKind, NodeList, RuleMatch, RuleValue, Tree, tokenize,
    };

    fn run(source: &str, rule: Rule) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()
    }

    fn lambda(rule: LambdaRule) -> Rule {
        Rule::Lambda(rule)
    }

    fn range(tree: &Tree, id: NodeId) -> String {
        let node = usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i));
        node.map_or_else(
            || String::from("?"),
            |node| format!("{}..{}", node.range.start, node.range.end),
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
            | RuleValue::Operator(_) => panic!("{source:?} gave no lambda value"),
        };
        assert_eq!(text, expected, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn refused(rule: Rule, source: &str) {
        assert!(run(source, rule).is_none(), "{source:?} matched");
    }

    #[test]
    fn params_build_every_part() {
        shape(
            lambda(LambdaRule::LambdaParams),
            "a, /, b=1, *c, d, e=2, **f: 0",
            26,
            "0..26 posonly=[0..1] args=[6..7] vararg=12..13 kwonly=[15..16,18..19] kw_defaults=[-,20..21] kwarg=25..26 defaults=[8..9]",
        );
    }

    #[test]
    fn parameters_alternatives() {
        let rule = lambda(LambdaRule::LambdaParameters);
        shape(
            rule,
            "a, /, b: 0",
            7,
            "0..7 posonly=[0..1] args=[6..7] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[]",
        );
        shape(
            rule,
            "a=1, /, b=2: 0",
            11,
            "0..11 posonly=[0..1] args=[8..9] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[2..3,10..11]",
        );
        shape(
            rule,
            "a, b=1,: 0",
            7,
            "0..7 posonly=[] args=[0..1,3..4] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[5..6]",
        );
        shape(
            rule,
            "a=1, *b: 0",
            7,
            "0..7 posonly=[] args=[0..1] vararg=6..7 kwonly=[] kw_defaults=[] kwarg=- defaults=[2..3]",
        );
        shape(
            rule,
            "**k: 0",
            3,
            "0..3 posonly=[] args=[] vararg=- kwonly=[] kw_defaults=[] kwarg=2..3 defaults=[]",
        );
        refused(rule, "/: 0");
        refused(rule, ": 0");
    }

    #[test]
    fn slash_rules() {
        shape(
            lambda(LambdaRule::LambdaSlashNoDefault),
            "a, b, /, c: 0",
            8,
            "0..1,3..4",
        );
        shape(
            lambda(LambdaRule::LambdaSlashNoDefault),
            "a, /: 0",
            4,
            "0..1",
        );
        refused(lambda(LambdaRule::LambdaSlashNoDefault), "a, /x");
        refused(lambda(LambdaRule::LambdaSlashNoDefault), "/, a");
        shape(
            lambda(LambdaRule::LambdaSlashWithDefault),
            "a, b=1, /, c=2: 0",
            10,
            "[0..1] [3..4=5..6]",
        );
        refused(lambda(LambdaRule::LambdaSlashWithDefault), "a, /, b=1: 0");
    }

    #[test]
    fn star_rules() {
        let rule = lambda(LambdaRule::LambdaStarEtc);
        shape(rule, "*, a, b=1, **k: 0", 14, "- [3..4=-,6..7=8..9] 13..14");
        shape(rule, "*a, b, **k: 0", 10, "1..2 [4..5=-] 9..10");
        shape(rule, "**k: 0", 3, "- [] 2..3");
        refused(rule, "*: 0");
        refused(rule, "*, **k: 0");
        shape(rule, "*a, *b: 0", 3, "1..2 [] -");
        shape(lambda(LambdaRule::LambdaKwds), "**k,: 0", 4, "2..3");
    }

    #[test]
    fn single_parameters() {
        shape(
            lambda(LambdaRule::LambdaParamWithDefault),
            "a=1, b",
            4,
            "0..1=2..3",
        );
        refused(lambda(LambdaRule::LambdaParamWithDefault), "a, b");
        shape(
            lambda(LambdaRule::LambdaParamMaybeDefault),
            "a, b",
            2,
            "0..1=-",
        );
        shape(
            lambda(LambdaRule::LambdaParamMaybeDefault),
            "a=1: 0",
            3,
            "0..1=2..3",
        );
        shape(lambda(LambdaRule::LambdaParamNoDefault), "a: 0", 1, "0..1");
        refused(lambda(LambdaRule::LambdaParamNoDefault), "a b");
        shape(lambda(LambdaRule::LambdaParam), "match", 5, "0..5");
        refused(lambda(LambdaRule::LambdaParam), "1");
        refused(lambda(LambdaRule::LambdaParam), "if");
        refused(lambda(LambdaRule::LambdaKwds), "**");
    }

    #[test]
    fn default_reads_an_expression() {
        let rule = Rule::Parameter(ParameterRule::Default);
        let Some(found) = run("=1 if x else 2", rule) else {
            panic!("default did not match");
        };
        assert_eq!(found.end, 14);
        refused(rule, "1");
        refused(rule, "=");
    }

    #[test]
    fn lambdef_builds_empty_arguments() {
        let rule = Rule::Expression2(ExpressionRule2::Lambdef);
        let Some(found) = run("lambda: 0", rule) else {
            panic!("lambdef did not match");
        };
        let RuleValue::Node(id) = found.value else {
            panic!("lambdef gave no node");
        };
        let node = &found.tree.nodes[usize::try_from(id.0).unwrap_or(0)];
        let NodeKind::Expr(Expr::Lambda { args, .. }) = &node.kind else {
            panic!("lambdef gave no lambda");
        };
        assert_eq!(
            arguments(&found.tree, *args),
            "6..6 posonly=[] args=[] vararg=- kwonly=[] kw_defaults=[] kwarg=- defaults=[]"
        );
        assert_eq!((node.range.start, node.range.end), (0, 9));
        refused(rule, "lambda x");
        refused(rule, "lambda x:");
        refused(rule, "x");
    }
}
