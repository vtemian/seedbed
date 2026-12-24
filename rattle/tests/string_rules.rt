#[cfg(test)]
mod tests {
    use seedbed_python::dispatch::{Rule, StatementRule, StringRule};
    use seedbed_python::{
        Expr, LiteralKind, NodeId, NodeKind, RuleMatch, RuleValue, TokenKind, Tree, tokenize,
    };

    fn run(source: &str, rule: Rule, from: Option<TokenKind>) -> Option<RuleMatch> {
        let tokens = tokenize(source.as_bytes()).ok()?;
        let begin = match from {
            Some(kind) => tokens.iter().position(|token| token.kind == kind)?,
            None => 0,
        };
        seedbed_python::parse_rule(source.as_bytes(), &tokens[begin..], rule)
            .ok()
            .flatten()
    }

    fn node(tree: &Tree, id: NodeId) -> Option<&seedbed_python::Node> {
        usize::try_from(id.0).ok().and_then(|i| tree.nodes.get(i))
    }

    fn items(tree: &Tree, start: u32, len: u32) -> String {
        let begin = usize::try_from(start).unwrap_or(0);
        let count = usize::try_from(len).unwrap_or(0);
        let shown: Vec<String> = tree.lists[begin..begin + count]
            .iter()
            .map(|id| describe(tree, *id))
            .collect();
        shown.join(",")
    }

    fn describe(tree: &Tree, id: NodeId) -> String {
        let Some(found) = node(tree, id) else {
            return String::from("?");
        };
        let span = format!("{}..{}", found.range.start, found.range.end);
        let NodeKind::Expr(expr) = &found.kind else {
            return format!("?@{span}");
        };
        match expr {
            Expr::Constant { value, .. } => {
                let kind = match value.kind {
                    LiteralKind::Bytes => "B",
                    LiteralKind::Str => "S",
                    LiteralKind::Int
                    | LiteralKind::Float
                    | LiteralKind::Complex
                    | LiteralKind::True
                    | LiteralKind::False
                    | LiteralKind::None
                    | LiteralKind::Ellipsis => "?",
                };
                format!("{kind}@{span}")
            }
            Expr::JoinedStr { values } => {
                format!("J@{span}[{}]", items(tree, values.start, values.len))
            }
            Expr::FormattedValue {
                value,
                conversion,
                format_spec,
            } => {
                let spec =
                    format_spec.map_or_else(String::new, |s| format!(";{}", describe(tree, s)));
                format!(
                    "F@{span}/{}[{}{spec}]",
                    i64::from(*conversion).min(1000),
                    describe(tree, *value)
                )
            }
            Expr::TemplateStr { values } => {
                format!("P@{span}[{}]", items(tree, values.start, values.len))
            }
            Expr::Interpolation {
                value,
                str,
                conversion,
                format_spec,
            } => {
                let spec =
                    format_spec.map_or_else(String::new, |s| format!(";{}", describe(tree, s)));
                format!(
                    "I@{span}/{}<{}..{}>[{}{spec}]",
                    i64::from(*conversion).min(1000),
                    str.range.start,
                    str.range.end,
                    describe(tree, *value)
                )
            }
            Expr::Name { .. } => format!("N@{span}"),
            Expr::Tuple { elts, .. } => format!("T@{span}[{}]", items(tree, elts.start, elts.len)),
            Expr::Yield { .. } | Expr::YieldFrom { .. } => format!("Y@{span}"),
            Expr::Starred { .. } => format!("*@{span}"),
            Expr::BoolOp { .. }
            | Expr::NamedExpr { .. }
            | Expr::BinOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Dict { .. }
            | Expr::Set { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Await { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. }
            | Expr::List { .. }
            | Expr::Slice { .. } => format!("?@{span}"),
        }
    }

    fn shape(source: &str, rule: Rule, from: Option<TokenKind>, end: usize, expected: &str) {
        let Some(found) = run(source, rule, from) else {
            panic!("{source:?} did not match");
        };
        let RuleValue::Node(id) = &found.value else {
            panic!("{source:?} gave no node");
        };
        assert_eq!(describe(&found.tree, *id), expected, "{source:?}");
        assert_eq!(found.end, end, "{source:?}");
    }

    fn refuses(source: &str, rule: Rule, from: Option<TokenKind>) {
        assert!(run(source, rule, from).is_none(), "{source:?}");
    }

    fn string() -> Rule {
        Rule::String(StringRule::String)
    }

    fn strings() -> Rule {
        Rule::String(StringRule::Strings)
    }

    fn fstring() -> Rule {
        Rule::String(StringRule::Fstring)
    }

    fn middle() -> Rule {
        Rule::String(StringRule::FstringMiddle)
    }

    fn field() -> Rule {
        Rule::String(StringRule::FstringReplacementField)
    }

    fn conversion() -> Rule {
        Rule::String(StringRule::FstringConversion)
    }

    fn full_spec() -> Rule {
        Rule::String(StringRule::FstringFullFormatSpec)
    }

    fn spec() -> Rule {
        Rule::String(StringRule::FstringFormatSpec)
    }

    fn tstring() -> Rule {
        Rule::String(StringRule::Tstring)
    }

    fn tmiddle() -> Rule {
        Rule::String(StringRule::TstringMiddle)
    }

    fn tfield() -> Rule {
        Rule::String(StringRule::TstringReplacementField)
    }

    fn tfull_spec() -> Rule {
        Rule::String(StringRule::TstringFullFormatSpec)
    }

    fn tspec() -> Rule {
        Rule::String(StringRule::TstringFormatSpec)
    }

    fn tspec_field() -> Rule {
        Rule::String(StringRule::TstringFormatSpecReplacementField)
    }

    fn rhs() -> Rule {
        Rule::Statement(StatementRule::AnnotatedRhs)
    }

    #[test]
    fn string_reads_one_literal_and_its_kind() {
        shape("'a' 'b'\n", string(), None, 3, "S@0..3");
        shape("b'a' 'b'\n", string(), None, 4, "B@0..4");
        shape("rb'a'\n", string(), None, 5, "B@0..5");
        shape("u'a'\n", string(), None, 4, "S@0..4");
        refuses("f'a'\n", string(), None);
        refuses("x\n", string(), None);
    }

    #[test]
    fn strings_joins_plain_literals_into_one_constant() {
        shape("'a'\n", strings(), None, 3, "S@0..3");
        shape("'a' 'b'\n", strings(), None, 7, "S@0..7");
        shape("'a'  'b' 'c' x\n", strings(), None, 12, "S@0..12");
        shape("b'a' b'b'\n", strings(), None, 9, "B@0..9");
        shape("'' ''\n", strings(), None, 5, "S@0..5");
        refuses("x 'a'\n", strings(), None);
    }

    #[test]
    fn strings_with_an_fstring_gives_a_joined_string() {
        shape("f''\n", strings(), None, 3, "J@0..3[]");
        shape("'a' f'b'\n", strings(), None, 8, "J@0..8[S@0..7]");
        shape(
            "f'a' 'b' f'{x}c'\n",
            strings(),
            None,
            16,
            "J@0..16[S@2..8,F@11..14/1000[N@12..13],S@14..15]",
        );
        shape(
            "'' f'{x}'\n",
            strings(),
            None,
            9,
            "J@0..9[F@5..8/1000[N@6..7]]",
        );
        shape(
            "'a' '' f'{x}'\n",
            strings(),
            None,
            13,
            "J@0..13[S@0..6,F@9..12/1000[N@10..11]]",
        );
    }

    #[test]
    fn fstring_flattens_debug_text_and_drops_empty_pieces() {
        shape(
            "f'a{x=}b'\n",
            fstring(),
            None,
            9,
            "J@0..9[S@2..3,S@4..6,F@3..7/114[N@4..5],S@7..8]",
        );
        shape(
            "f'\\\n{x}'\n",
            fstring(),
            None,
            8,
            "J@0..8[F@4..7/1000[N@5..6]]",
        );
        shape("rf'\\\n'\n", fstring(), None, 6, "J@0..6[S@3..5]");
        shape("f'{{x}}'\n", fstring(), None, 8, "J@0..8[S@2..7]");
        shape("f'{{\\\n'\n", fstring(), None, 7, "J@0..7[S@2..4]");
        refuses("'a'\n", fstring(), None);
        refuses("f'{x\n", fstring(), None);
    }

    #[test]
    fn fstring_middle_takes_text_or_a_field() {
        shape(
            "f'ab{x}'\n",
            middle(),
            Some(TokenKind::FstringMiddle),
            4,
            "S@2..4",
        );
        shape(
            "f'ab{x}'\n",
            middle(),
            Some(TokenKind::Lbrace),
            7,
            "F@4..7/1000[N@5..6]",
        );
        refuses("f'ab{x}'\n", middle(), Some(TokenKind::FstringEnd));
        refuses("f'ab'\n", middle(), Some(TokenKind::FstringStart));
    }

    #[test]
    fn replacement_field_takes_debug_conversion_and_spec() {
        shape("{x}\n", field(), None, 3, "F@0..3/1000[N@1..2]");
        shape(
            "f'{x!r}'\n",
            field(),
            Some(TokenKind::Lbrace),
            7,
            "F@2..7/114[N@3..4]",
        );
        shape(
            "f'{x!s:>5}'\n",
            field(),
            Some(TokenKind::Lbrace),
            10,
            "F@2..10/115[N@3..4;J@6..9[S@7..9]]",
        );
        shape(
            "f'{x=}'\n",
            field(),
            Some(TokenKind::Lbrace),
            6,
            "J@2..6[S@3..5,F@2..6/114[N@3..4]]",
        );
        shape(
            "f'{x=:>5}'\n",
            field(),
            Some(TokenKind::Lbrace),
            9,
            "J@2..6[S@3..5,F@2..9/1000[N@3..4;J@5..8[S@6..8]]]",
        );
        shape(
            "f'{yield x}'\n",
            field(),
            Some(TokenKind::Lbrace),
            11,
            "F@2..11/1000[Y@3..10]",
        );
        shape(
            "f'{*a, b}'\n",
            field(),
            Some(TokenKind::Lbrace),
            9,
            "F@2..9/1000[T@3..8[*@3..5,N@7..8]]",
        );
        refuses("f'{}'\n", field(), Some(TokenKind::Lbrace));
        refuses("f'{x!}'\n", field(), Some(TokenKind::Lbrace));
        refuses("f'{=}'\n", field(), Some(TokenKind::Lbrace));
        refuses("x\n", field(), None);
    }

    #[test]
    fn conversion_reads_a_bang_and_a_name() {
        shape(
            "f'{x!r}'\n",
            conversion(),
            Some(TokenKind::Exclamation),
            6,
            "N@5..6",
        );
        shape(
            "f'{x!ab}'\n",
            conversion(),
            Some(TokenKind::Exclamation),
            7,
            "N@5..7",
        );
        refuses("f'{x!1}'\n", conversion(), Some(TokenKind::Exclamation));
        refuses("f'{x:a}'\n", conversion(), Some(TokenKind::Colon));
    }

    #[test]
    fn full_format_spec_folds_its_pieces() {
        shape(
            "f'{x:}'\n",
            full_spec(),
            Some(TokenKind::Colon),
            5,
            "J@4..5[]",
        );
        shape(
            "f'{x:ab}'\n",
            full_spec(),
            Some(TokenKind::Colon),
            7,
            "J@4..7[S@5..7]",
        );
        shape(
            "f'{x:a{y}b}'\n",
            full_spec(),
            Some(TokenKind::Colon),
            10,
            "J@4..10[S@5..6,F@6..9/1000[N@7..8],S@9..10]",
        );
        shape(
            "f'{x:a{y=}}'\n",
            full_spec(),
            Some(TokenKind::Colon),
            10,
            "J@4..10[S@5..9,F@6..10/114[N@7..8]]",
        );
        shape(
            "f'{x:\\\n}'\n",
            full_spec(),
            Some(TokenKind::Colon),
            7,
            "J@4..7[]",
        );
        refuses("f'{x!r}'\n", full_spec(), Some(TokenKind::Exclamation));
    }

    #[test]
    fn format_spec_takes_text_or_a_field() {
        shape(
            "f'{x:ab{y}}'\n",
            spec(),
            Some(TokenKind::FstringMiddle),
            7,
            "S@5..7",
        );
        shape("{y}\n", spec(), None, 3, "F@0..3/1000[N@1..2]");
        refuses("f'{x:ab}'\n", spec(), Some(TokenKind::Colon));
    }

    #[test]
    fn strings_joins_template_strings_into_one() {
        shape("t'a' t'b'\n", strings(), None, 9, "P@0..9[S@2..8]");
        shape(
            "t'a{b}' t'{c}'\n",
            strings(),
            None,
            14,
            "P@0..14[S@2..3,I@3..6/1000<4..5>[N@4..5],I@10..13/1000<11..12>[N@11..12]]",
        );
        shape(
            "t'{a=}' t'b'\n",
            strings(),
            None,
            12,
            "P@0..12[S@3..5,I@2..6/114<3..4>[N@3..4],S@10..11]",
        );
        shape("t'' t''\n", strings(), None, 7, "P@0..7[]");
        shape("t'a'\n", strings(), None, 4, "P@0..4[S@2..3]");
        shape(
            "t'{x}' t'{{'\n",
            strings(),
            None,
            12,
            "P@0..12[I@2..5/1000<3..4>[N@3..4],S@9..11]",
        );
        refuses("'a' t'b'\n", tstring(), None);
        shape("'a' t'b'\n", strings(), None, 3, "S@0..3");
        shape("t'a' 'b'\n", strings(), None, 4, "P@0..4[S@2..3]");
        shape("t'a' f'b'\n", strings(), None, 4, "P@0..4[S@2..3]");
        shape("f'a' t'b'\n", strings(), None, 4, "J@0..4[S@2..3]");
    }

    #[test]
    fn tstring_flattens_debug_text_and_drops_empty_pieces() {
        shape(
            "t'a{x=}b'\n",
            tstring(),
            None,
            9,
            "P@0..9[S@2..3,S@4..6,I@3..7/114<4..5>[N@4..5],S@7..8]",
        );
        shape(
            "t'\\\n{x}'\n",
            tstring(),
            None,
            8,
            "P@0..8[I@4..7/1000<5..6>[N@5..6]]",
        );
        shape("rt'\\\n'\n", tstring(), None, 6, "P@0..6[S@3..5]");
        shape("t'{{x}}'\n", tstring(), None, 8, "P@0..8[S@2..7]");
        shape("t'{{\\\n'\n", tstring(), None, 7, "P@0..7[S@2..4]");
        shape("T'a'\n", tstring(), None, 4, "P@0..4[S@2..3]");
        refuses("'a'\n", tstring(), None);
        refuses("f'a'\n", tstring(), None);
        refuses("t'{x\n", tstring(), None);
    }

    #[test]
    fn tstring_middle_takes_text_or_a_field() {
        shape(
            "t'ab{x}'\n",
            tmiddle(),
            Some(TokenKind::TstringMiddle),
            4,
            "S@2..4",
        );
        shape(
            "t'ab{x}'\n",
            tmiddle(),
            Some(TokenKind::Lbrace),
            7,
            "I@4..7/1000<5..6>[N@5..6]",
        );
        refuses("t'ab{x}'\n", tmiddle(), Some(TokenKind::TstringEnd));
        refuses("t'ab'\n", tmiddle(), Some(TokenKind::TstringStart));
    }

    #[test]
    fn tstring_replacement_field_builds_an_interpolation() {
        shape("{x}\n", tfield(), None, 3, "I@0..3/1000<1..2>[N@1..2]");
        shape(
            "t'{x!r}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            7,
            "I@2..7/114<3..4>[N@3..4]",
        );
        shape(
            "t'{x!s:>5}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            10,
            "I@2..10/115<3..4>[N@3..4;J@6..9[S@7..9]]",
        );
        shape(
            "t'{x=}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            6,
            "J@2..6[S@3..5,I@2..6/114<3..4>[N@3..4]]",
        );
        shape(
            "t'{x=:>5}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            9,
            "J@2..6[S@3..5,I@2..9/1000<3..4>[N@3..4;J@5..8[S@6..8]]]",
        );
        shape(
            "t'{ x  }'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            8,
            "I@2..8/1000<3..7>[N@4..5]",
        );
        shape(
            "t'{(x) !r}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            10,
            "I@2..10/114<3..7>[N@4..5]",
        );
        shape(
            "t'{x,}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            6,
            "I@2..6/1000<3..5>[T@3..5[N@3..4]]",
        );
        refuses("t'{}'\n", tfield(), Some(TokenKind::Lbrace));
        refuses("t'{x!}'\n", tfield(), Some(TokenKind::Lbrace));
        refuses("t'{=}'\n", tfield(), Some(TokenKind::Lbrace));
        refuses("x\n", tfield(), None);
    }

    #[test]
    fn interpolation_text_keeps_trivia_up_to_the_first_delimiter() {
        shape(
            "t'{ x =   !s}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            13,
            "J@2..11[S@3..10,I@2..13/115<3..6>[N@4..5]]",
        );
        shape(
            "t'{π\t:>3}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            10,
            "I@2..10/1000<3..6>[N@3..5;J@6..9[S@7..9]]",
        );
        shape(
            "t'{x\\\n  =\\\n  :>3}'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            17,
            "J@2..14[S@3..13,I@2..17/1000<3..8>[N@3..4;J@13..16[S@14..16]]]",
        );
        shape(
            "t'{x # ignored\r\n  }'\n",
            tfield(),
            Some(TokenKind::Lbrace),
            19,
            "I@2..19/1000<3..18>[N@3..4]",
        );
    }

    #[test]
    fn tstring_full_format_spec_folds_its_pieces_into_formatted_values() {
        shape(
            "t'{x:}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            5,
            "J@4..5[]",
        );
        shape(
            "t'{x:ab}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            7,
            "J@4..7[S@5..7]",
        );
        shape(
            "t'{x:a{y}b}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            10,
            "J@4..10[S@5..6,F@6..9/1000[N@7..8],S@9..10]",
        );
        shape(
            "t'{x:a{y=}}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            10,
            "J@4..10[S@5..9,F@6..10/114[N@7..8]]",
        );
        shape(
            "t'{x:\\\n}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            7,
            "J@4..7[]",
        );
        shape(
            "t'{x:\\N{DIGIT ONE}a}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            19,
            "S@4..19",
        );
        shape(
            "t'{x:\\N{DIGIT ONE}\\\n}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            20,
            "J@4..20[S@5..18]",
        );
        refuses("t'{x!r}'\n", tfull_spec(), Some(TokenKind::Exclamation));
    }

    #[test]
    fn tstring_format_spec_takes_text_or_a_formatted_value() {
        shape(
            "t'{x:ab{y}}'\n",
            tspec(),
            Some(TokenKind::TstringMiddle),
            7,
            "S@5..7",
        );
        shape("{y}\n", tspec(), None, 3, "F@0..3/1000[N@1..2]");
        shape(
            "t'{x:{y!r:>{z}}}'\n",
            tfull_spec(),
            Some(TokenKind::Colon),
            15,
            "J@4..15[F@5..15/114[N@6..7;J@9..14[S@10..11,F@11..14/1000[N@12..13]]]]",
        );
        refuses("t'{x:ab}'\n", tspec(), Some(TokenKind::Colon));
        refuses("{}\n", tspec_field(), None);
        shape("{y}\n", tspec_field(), None, 3, "F@0..3/1000[N@1..2]");
    }

    #[test]
    fn annotated_rhs_takes_yield_or_star_expressions() {
        shape("yield x\n", rhs(), None, 7, "Y@0..7");
        shape("x\n", rhs(), None, 1, "N@0..1");
        shape("a, b\n", rhs(), None, 4, "T@0..4[N@0..1,N@3..4]");
        shape("*a, b\n", rhs(), None, 5, "T@0..5[*@0..2,N@4..5]");
        refuses("=\n", rhs(), None);
    }
}
