use seedbed_typescript::{Arena, Items, Node, NodeId, NodeKind, Span};

use super::node_json;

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
        r#"["expression",{"kind":"Identifier","span":[0,1],"fields":[["spelling","\u0066"]]}],"#,
        r#"["questionDotToken",null],["typeArguments",{"span":[2,8],"values":["#,
        r#"{"kind":"NumberKeyword","span":[2,8],"fields":[]}],"trailingComma":false}],"#,
        r#"["arguments",{"span":[10,10],"values":[],"trailingComma":false}]]}"#,
    );
    assert_eq!(node_json(src, &arena, &root).unwrap(), expected);
}
