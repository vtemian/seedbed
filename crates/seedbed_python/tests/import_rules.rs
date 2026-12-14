#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{ImportRule, Rule, StatementRule};
    use seedbed_python::{Expr, NodeId, NodeKind, RuleValue, Stmt, Tree, tokenize};

    fn run(source: &str, rule: Rule) -> Option<(Tree, RuleValue, usize)> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let found = seedbed_python::parse_rule(source.as_bytes(), &tokens, rule)
            .ok()
            .flatten()?;
        Some((found.tree, found.value, found.end))
    }

    fn kind(tree: &Tree, id: NodeId) -> Option<&NodeKind> {
        let at = usize::try_from(id.0).ok()?;
        tree.nodes.get(at).map(|node| &node.kind)
    }

    fn text(source: &str, start: usize, end: usize) -> &str {
        &source[start..end]
    }

    fn alias(source: &str, tree: &Tree, id: NodeId) -> String {
        let at = usize::try_from(id.0).unwrap_or(usize::MAX);
        let Some(node) = tree.nodes.get(at) else {
            return "?".into();
        };
        let NodeKind::Alias(found) = &node.kind else {
            return "?".into();
        };
        let name = text(source, found.name.start, found.name.end);
        let asname = found.asname.map_or(String::from("-"), |range| {
            text(source, range.start, range.end).into()
        });
        format!("{name}/{asname}@{}..{}", node.range.start, node.range.end)
    }

    fn aliases(source: &str, tree: &Tree, ids: &[NodeId]) -> Vec<String> {
        ids.iter().map(|id| alias(source, tree, *id)).collect()
    }

    fn list(source: &str, rule: ImportRule) -> Option<(Vec<String>, usize)> {
        let (tree, value, end) = run(source, Rule::Import(rule))?;
        let RuleValue::Nodes(ids) = value else {
            return None;
        };
        Some((aliases(source, &tree, &ids), end))
    }

    fn one(source: &str, rule: ImportRule) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, Rule::Import(rule))?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        Some((alias(source, &tree, id), end))
    }

    fn statement(source: &str, rule: Rule) -> Option<(String, usize)> {
        let (tree, value, end) = run(source, rule)?;
        let RuleValue::Node(id) = value else {
            return None;
        };
        let at = usize::try_from(id.0).ok()?;
        let range = tree.nodes.get(at)?.range;
        let found = kind(&tree, id)?;
        let detail = if let NodeKind::Stmt(Stmt::Import { names }) = found {
            format!("Import {}", names.len)
        } else if let NodeKind::Stmt(Stmt::ImportFrom {
            module,
            names,
            level,
        }) = found
        {
            let module = module.map_or(String::from("-"), |item| {
                text(source, item.start, item.end).into()
            });
            format!("ImportFrom {module} {} level={level:?}", names.len)
        } else if let NodeKind::Expr(Expr::Name { id, .. }) = found {
            format!("Name {}", text(source, id.start, id.end))
        } else {
            "?".into()
        };
        Some((format!("{detail} {}..{}", range.start, range.end), end))
    }

    #[test]
    fn dotted_name_joins_across_dots_and_blanks() {
        assert_eq!(
            statement("a.b.c\n", Rule::Import(ImportRule::DottedName)),
            Some(("Name a.b.c 0..5".into(), 5))
        );
        assert_eq!(
            statement("a . b\n", Rule::Import(ImportRule::DottedName)),
            Some(("Name a . b 0..5".into(), 5))
        );
        assert_eq!(
            statement("a.b.\n", Rule::Import(ImportRule::DottedName)),
            Some(("Name a.b 0..3".into(), 3))
        );
        assert_eq!(
            statement(".a\n", Rule::Import(ImportRule::DottedName)),
            None
        );
    }

    #[test]
    fn dotted_as_name_reads_the_alias() {
        assert_eq!(
            one("a.b as c\n", ImportRule::DottedAsName),
            Some(("a.b/c@0..8".into(), 8))
        );
        assert_eq!(
            one("a.b as\n", ImportRule::DottedAsName),
            Some(("a.b/-@0..3".into(), 3))
        );
        assert_eq!(one("1\n", ImportRule::DottedAsName), None);
    }

    #[test]
    fn dotted_as_names_gather() {
        assert_eq!(
            list("a, b.c as d ,e\n", ImportRule::DottedAsNames),
            Some((
                vec!["a/-@0..1".into(), "b.c/d@3..11".into(), "e/-@13..14".into()],
                14
            ))
        );
        assert_eq!(
            list("a,\n", ImportRule::DottedAsNames),
            Some((vec!["a/-@0..1".into()], 1))
        );
        assert_eq!(list(",a\n", ImportRule::DottedAsNames), None);
    }

    #[test]
    fn import_from_as_name_is_a_plain_name() {
        assert_eq!(
            one("x as y\n", ImportRule::ImportFromAsName),
            Some(("x/y@0..6".into(), 6))
        );
        assert_eq!(
            one("x.y\n", ImportRule::ImportFromAsName),
            Some(("x/-@0..1".into(), 1))
        );
        assert_eq!(one("import\n", ImportRule::ImportFromAsName), None);
    }

    #[test]
    fn import_from_as_names_gather() {
        assert_eq!(
            list("a as b, c,\n", ImportRule::ImportFromAsNames),
            Some((vec!["a/b@0..6".into(), "c/-@8..9".into()], 9))
        );
        assert_eq!(list("*\n", ImportRule::ImportFromAsNames), None);
    }

    #[test]
    fn import_from_targets_alternatives() {
        assert_eq!(
            list("a, b\n", ImportRule::ImportFromTargets),
            Some((vec!["a/-@0..1".into(), "b/-@3..4".into()], 4))
        );
        assert_eq!(
            list("(a, b,)\n", ImportRule::ImportFromTargets),
            Some((vec!["a/-@1..2".into(), "b/-@4..5".into()], 7))
        );
        assert_eq!(
            list("(a)\n", ImportRule::ImportFromTargets),
            Some((vec!["a/-@1..2".into()], 3))
        );
        assert_eq!(
            list("*\n", ImportRule::ImportFromTargets),
            Some((vec!["*/-@0..1".into()], 1))
        );
        assert_eq!(list("a,\n", ImportRule::ImportFromTargets), None);
        assert_eq!(list("(*)\n", ImportRule::ImportFromTargets), None);
        assert_eq!(list("(a b)\n", ImportRule::ImportFromTargets), None);
        assert_eq!(list("()\n", ImportRule::ImportFromTargets), None);
    }

    #[test]
    fn import_name_builds_the_statement() {
        assert_eq!(
            statement("import a.b as c, d\n", Rule::Import(ImportRule::ImportName)),
            Some(("Import 2 0..18".into(), 18))
        );
        assert_eq!(
            statement("import\n", Rule::Import(ImportRule::ImportName)),
            None
        );
        assert_eq!(
            statement("from a import b\n", Rule::Import(ImportRule::ImportName)),
            None
        );
    }

    #[test]
    fn import_from_counts_dots() {
        let rule = Rule::Import(ImportRule::ImportFrom);
        let cases = [
            ("from a import b\n", "ImportFrom a 1 level=Some(0) 0..15"),
            (
                "from a.b import b, c\n",
                "ImportFrom a.b 2 level=Some(0) 0..20",
            ),
            ("from . import b\n", "ImportFrom - 1 level=Some(1) 0..15"),
            ("from .. import b\n", "ImportFrom - 1 level=Some(2) 0..16"),
            ("from ... import b\n", "ImportFrom - 1 level=Some(3) 0..17"),
            ("from .... import b\n", "ImportFrom - 1 level=Some(4) 0..18"),
            (
                "from ..... import b\n",
                "ImportFrom - 1 level=Some(5) 0..19",
            ),
            ("from ...a import b\n", "ImportFrom a 1 level=Some(3) 0..18"),
            ("from . . import b\n", "ImportFrom - 1 level=Some(2) 0..17"),
            (
                "from .a.b import (c, d,)\n",
                "ImportFrom a.b 2 level=Some(1) 0..24",
            ),
            ("from a import *\n", "ImportFrom a 1 level=Some(0) 0..15"),
        ];
        for (source, want) in cases {
            let got = statement(source, rule).map(|found| found.0);
            assert_eq!(got.as_deref(), Some(want), "{source}");
        }
        for source in [
            "from a import\n",
            "from import b\n",
            "from a b\n",
            "from a import b,\n",
            "from . a.\n",
            "from a.import b\n",
        ] {
            assert_eq!(statement(source, rule), None, "{source}");
        }
    }

    #[test]
    fn import_stmt_tries_both_forms() {
        let rule = Rule::Statement(StatementRule::ImportStmt);
        assert_eq!(
            statement("import a\n", rule),
            Some(("Import 1 0..8".into(), 8))
        );
        assert_eq!(
            statement("from a import b\n", rule),
            Some(("ImportFrom a 1 level=Some(0) 0..15".into(), 15))
        );
        assert_eq!(statement("pass\n", rule), None);
    }
}
