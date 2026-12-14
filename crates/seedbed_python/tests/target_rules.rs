#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, TargetRule};
    use seedbed_python::{RuleMatch, RuleValue, tokenize};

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

    #[test]
    fn attribute_and_subscript_targets_stop_at_the_name_while_t_primary_is_a_stub() {
        assert_eq!(count("a.b\n", TargetRule::TargetWithStarAtom), Some((1, 1)));
        assert_eq!(
            count("a[0]\n", TargetRule::TargetWithStarAtom),
            Some((1, 1))
        );
        assert_eq!(count("a.b\n", TargetRule::StarTarget), Some((1, 1)));
    }
}
