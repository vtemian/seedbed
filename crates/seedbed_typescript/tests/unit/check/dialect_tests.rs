use crate::full::check_stack::Handle;
use crate::full::check_view::{child, is_comma_token, items};
use crate::full::checked::{ANGLE_ARROW, ANGLE_ASSERTION, Error, JSX_COMMA_EXPRESSION, read};
use crate::full::{FileKind, SourceFile, parse_source_file};

fn parsed(source: &str, kind: FileKind) -> SourceFile {
    let Ok(file) = parse_source_file(source.as_bytes(), kind, 256) else {
        panic!("raw parse failed for {source}");
    };
    file
}

fn expression(file: &SourceFile) -> Handle {
    let statement = child(file, Handle::Source, 0, 0).unwrap();
    child(file, statement, 0, 0).unwrap()
}

fn violation(src: &str, kind: FileKind, priority: usize, target: &str) {
    let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
        panic!("expected checked refusal for {src}");
    };
    let start = src.find(target).unwrap();
    assert_eq!(hit.priority, priority);
    assert_eq!(
        (hit.span.start, hit.span.stop),
        (start, start + target.len())
    );
}

#[test]
fn operator_role_resolves_the_operator_child_even_with_trivia() {
    for (text, expected) in [("a /*x*/,b;", true), ("a+b;", false)] {
        let file = parsed(text, FileKind::Ts);
        let expr = expression(&file);
        let op = child(&file, expr, 1, 0).unwrap();
        assert_eq!(is_comma_token(&file, op), expected);
        assert!(!is_comma_token(&file, expr));
        assert!(child(&file, expr, 1, 1).is_none());
        assert!(items(&file, expr, 1).is_none());
    }
}

#[test]
fn type_parameters_preserve_absence_count_and_trailing_comma() {
    let ordinary = parsed("x=>x;", FileKind::Ts);
    let bare = expression(&ordinary);
    assert!(items(&ordinary, bare, 1).is_none());
    assert_eq!(items(&ordinary, bare, 2).unwrap().count, 1);
    for (text, count, trailing) in [
        ("<T>(x:T)=>x;", 1, false),
        ("<T,>(x:T)=>x;", 1, true),
        ("<T,U>(x:T)=>x;", 2, false),
    ] {
        let file = parsed(text, FileKind::Cts);
        let arrow = expression(&file);
        let list = items(&file, arrow, 1).unwrap();
        assert_eq!((list.count, list.trailing_comma), (count, trailing));
        assert!(child(&file, arrow, 1, count - 1).is_some());
        assert!(child(&file, arrow, 1, count).is_none());
    }
}

#[test]
fn jsx_comma_looks_at_the_immediate_expression() {
    for src in [
        "<A>{x,y}</A>;",
        "<A p={x,y}/>;",
        "<A>{...x,y}</A>;",
        "/*🍐*/<A>{x,y}</A>; enum E { #later }",
        "// @ts-ignore\n<A>{x,y}</A>;",
    ] {
        violation(src, FileKind::Tsx, JSX_COMMA_EXPRESSION, "x,y");
    }
    for src in [
        "<A>{(x,y)}</A>;",
        "<A {...x,y}/>;",
        "<A>{x+y}</A>;",
        "<A>{}</A>;",
    ] {
        assert!(read(src.as_bytes(), FileKind::Tsx, 256, 64).is_ok());
    }
}

#[test]
fn angle_checks_distinguish_constraint_from_default_and_trailing_separator() {
    for kind in [FileKind::Mts, FileKind::Cts, FileKind::Dmts, FileKind::Dcts] {
        violation(
            "declare enum E { x = <number>1 }",
            kind,
            ANGLE_ASSERTION,
            "<number>1",
        );
        violation("declare enum E { x = <T>(x:T)=>x }", kind, ANGLE_ARROW, "T");
        violation(
            "declare enum E { x = <T = number>(x:T)=>x }",
            kind,
            ANGLE_ARROW,
            "T = number",
        );
        for text in [
            "declare enum E { x = <T,>(x:T)=>x }",
            "declare enum E { x = <T,U>(x:T)=>x }",
            "declare enum E { x = <T extends number = number>(x:T)=>x }",
        ] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok());
        }
    }
    for kind in [FileKind::Ts, FileKind::Dts] {
        assert!(read(b"declare enum E { x = <T>(x:T)=>x }", kind, 256, 64).is_ok());
        assert!(read(b"declare enum E { x = <number>1 }", kind, 256, 64).is_ok());
    }
}
