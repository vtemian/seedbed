use crate::full::FileKind;
use crate::full::checked::{Error, read};

fn reject(source: &str, priority: usize, fragment: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(source.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {source}");
        };
        assert_eq!(hit.priority, priority, "{source}");
        let start = source.find(fragment).unwrap();
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + fragment.len())
        );
    }
}

#[test]
fn operator_kind_and_operand_position_matter() {
    for op in [
        "=", "+=", "-=", "*=", "**=", "/=", "%=", "<<=", ">>=", ">>>=", "&=", "|=", "^=", "&&=",
        "||=", "??=",
    ] {
        reject(&alloc::format!("f() {op} x;"), 26, "f()");
    }
    reject("x=f()++;", 28, "f()");
    reject("f() = g()++;", 26, "f()");
    reject("(f()++) = 0;", 26, "(f()++)");
    for source in [
        "x=f();",
        "f()==x;",
        "f()===x;",
        "+f();",
        "(o?.p).x++;",
        "x!=y;",
    ] {
        assert!(
            read(source.as_bytes(), FileKind::Ts, 256, 64).is_ok(),
            "{source}"
        );
    }
}

#[test]
fn destructuring_reaches_nested_targets_only_in_write_positions() {
    reject("[{x:f()}]=a;", 26, "f()");
    reject("([{x:[, ...obj?.x]}]=a);", 27, "obj?.x");
    reject("[...f()] = items;", 26, "f()");
    reject("[x] += y;", 26, "[x]");
    reject("for ([f()] of xs);", 26, "f()");
    for source in [
        "({x:y=0}=a);",
        "({[f()]:x}=a);",
        "[{x:f()}];",
        "x = [{x:f()}];",
        "([x] = a);",
        "[...f()];",
    ] {
        assert!(
            read(source.as_bytes(), FileKind::Ts, 256, 64).is_ok(),
            "{source}"
        );
    }
}

#[test]
fn wrapper_targets_preserve_the_outer_highlight() {
    reject("/*🍐*/(f() as number) = 1;", 26, "(f() as number)");
    reject("(obj?.x!) += 1;", 27, "(obj?.x!)");
    reject("obj?.x.y = z;", 27, "obj?.x.y");
    reject("++(a + b);", 28, "(a + b)");
    reject("obj?.[i]--;", 29, "obj?.[i]");
    reject("++(obj?.x);", 29, "(obj?.x)");
    assert!(read(b"(<T>obj.x) = y;", FileKind::Ts, 256, 64).is_ok());
}
