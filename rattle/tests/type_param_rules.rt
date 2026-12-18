#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, TypeParamRule};
    use seedbed_python::{NodeId, NodeKind, ParseError, RuleValue, Tree, TypeParam, tokenize};

    fn run(source: &str, rule: TypeParamRule) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, Rule::TypeParam(rule))
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn shape(tree: &Tree, id: NodeId) -> String {
        let at = usize::try_from(id.0).unwrap_or(usize::MAX);
        let Some(node) = tree.nodes.get(at) else {
            return "?".into();
        };
        let range = (node.range.start, node.range.end);
        let kind = match &node.kind {
            NodeKind::TypeParam(TypeParam::TypeVar {
                name,
                bound,
                default_value,
            }) => format!(
                "TypeVar {}..{} bound={} default={}",
                name.start,
                name.end,
                bound.is_some(),
                default_value.is_some()
            ),
            NodeKind::TypeParam(TypeParam::TypeVarTuple {
                name,
                default_value,
            }) => format!(
                "TypeVarTuple {}..{} default={}",
                name.start,
                name.end,
                default_value.is_some()
            ),
            NodeKind::TypeParam(TypeParam::ParamSpec {
                name,
                default_value,
            }) => format!(
                "ParamSpec {}..{} default={}",
                name.start,
                name.end,
                default_value.is_some()
            ),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_) => "other".into(),
        };
        format!("{kind} @{}..{}", range.0, range.1)
    }

    fn one(source: &str, rule: TypeParamRule) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        Some((shape(&tree, id), end))
    }

    fn many(source: &str, rule: TypeParamRule) -> Option<(Vec<String>, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Nodes(ids) = value else {
            return None;
        };
        Some((ids.iter().map(|id| shape(&tree, *id)).collect(), end))
    }

    #[test]
    fn a_type_variable_has_the_range_of_its_bound_and_default() {
        assert_eq!(
            one("T\n", TypeParamRule::TypeParam),
            Some(("TypeVar 0..1 bound=false default=false @0..1".into(), 1))
        );
        assert_eq!(
            one("T: int\n", TypeParamRule::TypeParam),
            Some(("TypeVar 0..1 bound=true default=false @0..6".into(), 6))
        );
        assert_eq!(
            one("T = int\n", TypeParamRule::TypeParam),
            Some(("TypeVar 0..1 bound=false default=true @0..7".into(), 7))
        );
        assert_eq!(
            one("T: int = str\n", TypeParamRule::TypeParam),
            Some(("TypeVar 0..1 bound=true default=true @0..12".into(), 12))
        );
    }

    #[test]
    fn a_variadic_and_a_parameter_specification_start_at_their_star() {
        assert_eq!(
            one("*Ts\n", TypeParamRule::TypeParam),
            Some(("TypeVarTuple 1..3 default=false @0..3".into(), 3))
        );
        assert_eq!(
            one("*Ts = *a\n", TypeParamRule::TypeParam),
            Some(("TypeVarTuple 1..3 default=true @0..8".into(), 8))
        );
        assert_eq!(
            one("**P\n", TypeParamRule::TypeParam),
            Some(("ParamSpec 2..3 default=false @0..3".into(), 3))
        );
        assert_eq!(
            one("**P = [int]\n", TypeParamRule::TypeParam),
            Some(("ParamSpec 2..3 default=true @0..11".into(), 11))
        );
        assert_eq!(
            one("*Ts: int\n", TypeParamRule::TypeParam).map(|f| f.1),
            Some(3)
        );
        assert_eq!(
            one("**P: int\n", TypeParamRule::TypeParam).map(|f| f.1),
            Some(3)
        );
        assert!(one("*\n", TypeParamRule::TypeParam).is_none());
        assert!(one("**\n", TypeParamRule::TypeParam).is_none());
        assert!(one("1\n", TypeParamRule::TypeParam).is_none());
    }

    #[test]
    fn the_single_default_rules_read_one_expression() {
        assert_eq!(
            one(": a if b else c\n", TypeParamRule::TypeParamBound).map(|f| f.1),
            Some(15)
        );
        assert!(one(": *a\n", TypeParamRule::TypeParamBound).is_none());
        assert!(one(":\n", TypeParamRule::TypeParamBound).is_none());
        assert!(one("= *a\n", TypeParamRule::TypeParamDefault).is_none());
        assert_eq!(
            one("= a\n", TypeParamRule::TypeParamDefault).map(|f| f.1),
            Some(3)
        );
        assert_eq!(
            one("= *a\n", TypeParamRule::TypeParamStarredDefault).map(|f| f.1),
            Some(4)
        );
        assert_eq!(
            one("= a\n", TypeParamRule::TypeParamStarredDefault).map(|f| f.1),
            Some(3)
        );
        assert!(one("= **a\n", TypeParamRule::TypeParamStarredDefault).is_none());
        assert!(one("a\n", TypeParamRule::TypeParamBound).is_none());
        assert!(one(": a\n", TypeParamRule::TypeParamDefault).is_none());
    }

    #[test]
    fn the_sequence_takes_a_trailing_comma_and_stops_before_a_second_one() {
        let (items, end) = many("T, U,\n", TypeParamRule::TypeParamSeq).unwrap_or_default();
        assert_eq!(items.len(), 2);
        assert_eq!(end, 5);
        let (items, end) = many("T, U\n", TypeParamRule::TypeParamSeq).unwrap_or_default();
        assert_eq!(items.len(), 2);
        assert_eq!(end, 4);
        let (items, end) = many("T,, U\n", TypeParamRule::TypeParamSeq).unwrap_or_default();
        assert_eq!(items.len(), 1);
        assert_eq!(end, 2);
        assert!(many(",\n", TypeParamRule::TypeParamSeq).is_none());
        assert!(many("\n", TypeParamRule::TypeParamSeq).is_none());
    }

    #[test]
    fn the_list_needs_both_brackets_and_one_parameter() {
        let (items, end) = many("[T, *Ts, **P]\n", TypeParamRule::TypeParams).unwrap_or_default();
        assert_eq!(items.len(), 3);
        assert_eq!(end, 13);
        assert_eq!(
            many("[T,]\n", TypeParamRule::TypeParams).map(|f| f.1),
            Some(4)
        );
        assert!(many("[]\n", TypeParamRule::TypeParams).is_none());
        assert!(many("[T\n", TypeParamRule::TypeParams).is_none());
        assert!(many("T]\n", TypeParamRule::TypeParams).is_none());
        assert!(many("[T U]\n", TypeParamRule::TypeParams).is_none());
    }

    fn refused_quickly(source: &str) {
        let started = std::time::Instant::now();
        let refused = tokenize(source.as_bytes()).is_ok_and(|tokens| {
            matches!(
                seedbed_python::parse(source.as_bytes(), &tokens),
                Err(ParseError::InvalidSyntax { .. })
            )
        });
        let elapsed = started.elapsed();
        assert!(refused, "{source}");
        assert!(elapsed.as_secs() < 2, "{elapsed:?} {source}");
    }

    #[test]
    fn long_and_nested_type_parameter_lists_are_refused_in_linear_time() {
        let names = vec!["T: (a, b) = c"; 400].join(", ");
        refused_quickly(&format!("def f[{names}](): x = =\n"));
        refused_quickly(&format!("def f[{names},,](): pass\n"));
        let mut source = String::new();
        for level in 0..40 {
            let pad = " ".repeat(level);
            source.push_str(&[pad.as_str(), "class C[T: int, *Ts = *a, **P = b]:\n"].concat());
        }
        source.push_str(&" ".repeat(40));
        source.push_str("x = =\n");
        refused_quickly(&source);
        let mut source = String::new();
        for level in 0..40 {
            let pad = " ".repeat(level);
            source.push_str(&[pad.as_str(), "def f[T = (1, 2)](a=(3,)):\n"].concat());
        }
        source.push_str(&" ".repeat(40));
        source.push_str("type X[T: y] = =\n");
        refused_quickly(&source);
    }
}
