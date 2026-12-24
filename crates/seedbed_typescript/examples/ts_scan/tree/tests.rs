use seedbed_typescript::{Arena, Items, MAX_DEPTH, Mode, Node, NodeId, NodeKind, Span, TokenKind};

use super::{Fields, node_json, rule_row};

#[test]
fn identifier_keeps_the_spelling_and_each_scalar_between_escapes() {
    let src = r".\u0061𐐀\u{63};";
    let node = Node {
        span: Span { start: 1, stop: 17 },
        kind: NodeKind::Identifier,
    };
    let expected = concat!(
        r#"{"kind":"Identifier","span":[1,17],"fields":["#,
        r#"["spelling","\u005c\u0075\u0030\u0030\u0036\u0031\ud801\udc00\u005c\u0075\u007b\u0036\u0033\u007d"],"#,
        r#"["value","\u0061\ud801\udc00\u0063"]]}"#,
    );
    assert_eq!(
        node_json(src.as_bytes(), &Arena::empty(), &node).unwrap(),
        expected
    );
}

#[test]
fn identifier_rejects_truncated_escapes_and_surrogates() {
    for (src, stop) in [(br"\u0061", 5), (br"\ud800", 6)] {
        let node = Node {
            span: Span { start: 0, stop },
            kind: NodeKind::Identifier,
        };
        assert!(node_json(src, &Arena::empty(), &node).is_err());
    }
}

#[test]
fn numeric_flags_follow_the_complete_literal() {
    let arena = Arena::empty();
    for (raw, flags) in [
        (".5", 0),
        ("1.e2", 16),
        ("1_2.3E-4", 528),
        ("0xAB_CD", 576),
        ("0b10", 128),
        ("0o77", 256),
    ] {
        let text = format!("={raw};");
        let fields = Fields {
            src: text.as_bytes(),
            arena: &arena,
        };
        let span = Span {
            start: 1,
            stop: 1 + raw.len(),
        };
        let row = fields.number(span).unwrap();
        assert!(row.ends_with(&format!(r#"["numericLiteralFlags",{flags}]"#)));
    }
}

#[test]
fn bigint_keeps_the_prefix_case_and_separators() {
    let node = Node {
        span: Span { start: 1, stop: 9 },
        kind: NodeKind::BigIntLiteral,
    };
    let expected = concat!(
        r#"{"kind":"BigIntLiteral","span":[1,9],"fields":["#,
        r#"["spelling","\u0030\u0058\u0061\u0042\u005f\u0043\u0064\u006e"]]}"#,
    );
    assert_eq!(
        node_json(b"=0XaB_Cdn;", &Arena::empty(), &node).unwrap(),
        expected
    );
}

#[test]
fn strings_keep_spelling_utf16_units_and_extended_escapes() {
    for (raw, spelling, units, extended) in [
        ("'a'", r"\u0027\u0061\u0027", "97", false),
        ("\"\"", r"\u0022\u0022", "", false),
        (
            r"'\uD800'",
            r"\u0027\u005c\u0075\u0044\u0038\u0030\u0030\u0027",
            "55296",
            false,
        ),
        (
            r"'\u{61}'",
            r"\u0027\u005c\u0075\u007b\u0036\u0031\u007d\u0027",
            "97",
            true,
        ),
    ] {
        let src = format!("={raw};");
        let stop = 1 + raw.len();
        let node = Node {
            span: Span { start: 1, stop },
            kind: NodeKind::StringLiteral,
        };
        let expected = format!(
            r#"{{"kind":"StringLiteral","span":[1,{stop}],"fields":[["spelling","{spelling}"],["value",[{units}]],["singleQuote",null],["hasExtendedUnicodeEscape",{extended}]]}}"#
        );
        assert_eq!(
            node_json(src.as_bytes(), &Arena::empty(), &node).unwrap(),
            expected
        );
    }
}

#[test]
fn string_replay_rejects_malformed_literals_and_inexact_spans() {
    for (text, start, stop) in [
        (r"'\x0'", 0, 5),
        ("'a", 0, 2),
        (" 'a'", 0, 4),
        ("='a'", 1, 3),
        ("'a';", 0, 4),
        ("'a'", 0, 4),
    ] {
        let node = Node {
            span: Span { start, stop },
            kind: NodeKind::StringLiteral,
        };
        assert!(
            node_json(text.as_bytes(), &Arena::empty(), &node).is_err(),
            "{text}"
        );
    }
}

#[test]
fn numeric_replay_rejects_mismatched_spans_and_kinds() {
    let arena = Arena::empty();
    for (text, stop) in [("1.2", 1), ("1;", 2), ("1n", 2), ("1a", 1), ("x", 1)] {
        let fields = Fields {
            src: text.as_bytes(),
            arena: &arena,
        };
        assert!(fields.number(Span { start: 0, stop }).is_err(), "{text}");
    }
}

#[test]
fn whole_file_errors_distinguish_exhaustion_from_syntax_without_a_trace() {
    let nested = format!("{}x;", "if(x)".repeat(MAX_DEPTH));
    for rule in ["run_file", "run_checks"] {
        assert_eq!(
            rule_row(nested.as_bytes(), 0, Mode::Ts, rule).unwrap(),
            r#"{"error":"exhausted"}"#
        );
        assert_eq!(
            rule_row(b"x; )", 0, Mode::Tsx, rule).unwrap(),
            r#"{"error":"syntaxError","offset":3}"#
        );
    }
}

fn add(arena: &mut Arena, start: usize, stop: usize, kind: NodeKind) -> NodeId {
    arena
        .push(Node {
            span: Span { start, stop },
            kind,
        })
        .ok()
        .unwrap()
}

#[test]
fn jsx_this_is_a_keyword_as_a_tag_and_an_identifier_as_an_attribute() {
    let src = b"<this this={1}/>";
    let mut arena = Arena::empty();
    let tag = add(&mut arena, 1, 5, NodeKind::ThisKeyword);
    let name = add(&mut arena, 6, 10, NodeKind::Identifier);
    let value = add(&mut arena, 12, 13, NodeKind::NumericLiteral);
    let value = add(&mut arena, 11, 14, NodeKind::JsxExpression { value });
    let attr = add(&mut arena, 6, 14, NodeKind::JsxAttribute { name, value });
    let properties = Items {
        span: Span { start: 5, stop: 14 },
        values: vec![attr],
        trailing_comma: false,
    };
    let attrs = add(&mut arena, 6, 14, NodeKind::JsxAttributes { properties });
    let fields = Fields { src, arena: &arena };
    let element = fields.element(tag, None, attrs).unwrap();
    assert!(element.starts_with(r#"["tagName",{"kind":"ThisKeyword","span":[1,5],"fields":[]}]"#));
    assert!(element.contains(r#"["name",{"kind":"Identifier","span":[6,10]"#));
    assert!(fields.attribute(tag, value).is_err());
    assert!(fields.property(name, tag).is_err());
    assert!(fields.element(value, None, attrs).is_err());
}

#[test]
fn file_keeps_statement_list_bounds_and_eof_after_trivia() {
    let src = b" if(a)b; \n";
    let mut arena = Arena::empty();
    let condition = add(&mut arena, 4, 5, NodeKind::Identifier);
    let value = add(&mut arena, 6, 7, NodeKind::Identifier);
    let yes = add(&mut arena, 6, 8, NodeKind::ExpressionStatement { value });
    let branch = NodeKind::IfStatement {
        condition,
        yes,
        otherwise: None,
    };
    let statements = Items {
        span: Span { start: 0, stop: 8 },
        values: vec![add(&mut arena, 1, 8, branch)],
        trailing_comma: false,
    };
    let root = Node {
        span: Span { start: 0, stop: 10 },
        kind: NodeKind::SourceFile {
            statements,
            end_of_file: add(&mut arena, 10, 10, NodeKind::EndOfFileToken),
        },
    };
    let expected = concat!(
        r#"{"kind":"SourceFile","span":[0,10],"fields":["#,
        r#"["statements",{"span":[0,8],"values":[{"kind":"IfStatement","span":[1,8],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[4,5],"fields":[["spelling","\u0061"],["value","\u0061"]]}],"#,
        r#"["thenStatement",{"kind":"ExpressionStatement","span":[6,8],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[6,7],"fields":[["spelling","\u0062"],["value","\u0062"]]}]]}],"#,
        r#"["elseStatement",null]]}],"trailingComma":false}],"#,
        r#"["endOfFileToken",{"kind":"EndOfFileToken","span":[10,10],"fields":[]}]]}"#,
    );
    assert_eq!(node_json(src, &arena, &root).unwrap(), expected);
}

#[test]
fn if_statement_keeps_a_present_else_branch() {
    let src = b"if(a)b;else c;";
    let mut arena = Arena::empty();
    let condition = add(&mut arena, 3, 4, NodeKind::Identifier);
    let value = add(&mut arena, 5, 6, NodeKind::Identifier);
    let yes = add(&mut arena, 5, 7, NodeKind::ExpressionStatement { value });
    let value = add(&mut arena, 12, 13, NodeKind::Identifier);
    let root = Node {
        span: Span { start: 0, stop: 14 },
        kind: NodeKind::IfStatement {
            condition,
            yes,
            otherwise: Some(add(
                &mut arena,
                12,
                14,
                NodeKind::ExpressionStatement { value },
            )),
        },
    };
    let expected = concat!(
        r#"{"kind":"IfStatement","span":[0,14],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[3,4],"fields":[["spelling","\u0061"],["value","\u0061"]]}],"#,
        r#"["thenStatement",{"kind":"ExpressionStatement","span":[5,7],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[5,6],"fields":[["spelling","\u0062"],["value","\u0062"]]}]]}],"#,
        r#"["elseStatement",{"kind":"ExpressionStatement","span":[12,14],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[12,13],"fields":[["spelling","\u0063"],["value","\u0063"]]}]]}]]}"#,
    );
    assert_eq!(node_json(src, &arena, &root).unwrap(), expected);
}

#[test]
fn division_and_shift_keep_their_operators_and_literal_spellings() {
    let src = b"/a/ / 2 >> 1";
    let mut arena = Arena::empty();
    let lhs = add(&mut arena, 0, 3, NodeKind::RegularExpressionLiteral);
    let op = add(&mut arena, 4, 5, NodeKind::SlashToken);
    let rhs = add(&mut arena, 6, 7, NodeKind::NumericLiteral);
    let lhs = add(
        &mut arena,
        0,
        7,
        NodeKind::BinaryExpression { lhs, op, rhs },
    );
    let op = add(&mut arena, 8, 10, NodeKind::GreaterThanGreaterThanToken);
    let rhs = add(&mut arena, 11, 12, NodeKind::NumericLiteral);
    let root = Node {
        span: Span { start: 0, stop: 12 },
        kind: NodeKind::BinaryExpression { lhs, op, rhs },
    };
    let expected = concat!(
        r#"{"kind":"BinaryExpression","span":[0,12],"fields":["#,
        r#"["left",{"kind":"BinaryExpression","span":[0,7],"fields":["#,
        r#"["left",{"kind":"RegularExpressionLiteral","span":[0,3],"fields":[["spelling","\u002f\u0061\u002f"]]}],"#,
        r#"["operatorToken",{"kind":"SlashToken","span":[4,5],"fields":[]}],"#,
        r#"["right",{"kind":"NumericLiteral","span":[6,7],"fields":[["spelling","\u0032"],["numericLiteralFlags",0]]}]]}],"#,
        r#"["operatorToken",{"kind":"GreaterThanGreaterThanToken","span":[8,10],"fields":[]}],"#,
        r#"["right",{"kind":"NumericLiteral","span":[11,12],"fields":[["spelling","\u0031"],["numericLiteralFlags",0]]}]]}"#,
    );
    assert_eq!(node_json(src, &arena, &root).unwrap(), expected);
}

#[test]
fn generic_call_keeps_type_arguments_and_empty_arguments() {
    let src = b"f<number>()";
    let mut arena = Arena::empty();
    let base = add(&mut arena, 0, 1, NodeKind::Identifier);
    let number = add(&mut arena, 2, 8, NodeKind::NumberKeyword);
    let types = Some(Items {
        span: Span { start: 2, stop: 8 },
        values: vec![number],
        trailing_comma: false,
    });
    let args = Items {
        span: Span {
            start: 10,
            stop: 10,
        },
        values: vec![],
        trailing_comma: false,
    };
    let root = Node {
        span: Span { start: 0, stop: 11 },
        kind: NodeKind::CallExpression { base, types, args },
    };
    let expected = concat!(
        r#"{"kind":"CallExpression","span":[0,11],"fields":["#,
        r#"["expression",{"kind":"Identifier","span":[0,1],"fields":[["spelling","\u0066"],["value","\u0066"]]}],"#,
        r#"["questionDotToken",null],["typeArguments",{"span":[2,8],"values":["#,
        r#"{"kind":"NumberKeyword","span":[2,8],"fields":[]}],"trailingComma":false}],"#,
        r#"["arguments",{"span":[10,10],"values":[],"trailingComma":false}]]}"#,
    );
    assert_eq!(node_json(src, &arena, &root).unwrap(), expected);
}

const ANNOTATED: &[u8] = b"const x: number = 1 ;";

fn annotated_statement(arena: &mut Arena, keyword: TokenKind) -> Node {
    let name = add(arena, 6, 7, NodeKind::Identifier);
    let annotation = add(arena, 9, 15, NodeKind::NumberKeyword);
    let initializer = add(arena, 18, 19, NodeKind::NumericLiteral);
    let declaration = add(
        arena,
        6,
        19,
        NodeKind::VariableDeclaration {
            name,
            annotation: Some(annotation),
            initializer,
        },
    );
    let declaration_list = add(
        arena,
        0,
        19,
        NodeKind::VariableDeclarationList {
            keyword,
            declarations: Items {
                span: Span { start: 5, stop: 19 },
                values: vec![declaration],
                trailing_comma: false,
            },
        },
    );
    Node {
        span: Span { start: 0, stop: 21 },
        kind: NodeKind::VariableStatement { declaration_list },
    }
}

#[test]
fn annotated_const_keeps_statement_list_and_declaration_ranges() {
    let mut arena = Arena::empty();
    let root = annotated_statement(&mut arena, TokenKind::KwConst);
    let expected = concat!(
        r#"{"kind":"VariableStatement","span":[0,21],"fields":["#,
        r#"["modifiers",null],["declarationList",{"kind":"VariableDeclarationList","span":[0,19],"fields":["#,
        r#"["keyword","const"],["declarations",{"span":[5,19],"values":["#,
        r#"{"kind":"VariableDeclaration","span":[6,19],"fields":["#,
        r#"["name",{"kind":"Identifier","span":[6,7],"fields":[["spelling","\u0078"],["value","\u0078"]]}],"#,
        r#"["exclamationToken",null],["type",{"kind":"NumberKeyword","span":[9,15],"fields":[]}],"#,
        r#"["initializer",{"kind":"NumericLiteral","span":[18,19],"fields":["#,
        r#"["spelling","\u0031"],["numericLiteralFlags",0]]}]]}],"#,
        r#""trailingComma":false}]]}]]}"#,
    );
    assert_eq!(node_json(ANNOTATED, &arena, &root).unwrap(), expected);
}

#[test]
fn declaration_list_rejects_an_invalid_keyword() {
    let mut arena = Arena::empty();
    let root = annotated_statement(&mut arena, TokenKind::KwIf);
    assert!(node_json(ANNOTATED, &arena, &root).is_err());
}
