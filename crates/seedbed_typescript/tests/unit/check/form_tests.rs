use crate::full::FileKind;
use crate::full::checked::{Error, read};

type Row = (&'static str, usize, usize, usize, &'static str);

const ROWS: &[Row] = &[
    ("enum E { [k] }", 334, 9, 12, "enum E { [\"k\"] }"),
    ("enum E { [-1] = 1 }", 334, 9, 13, "enum E { [`k`] = 1 }"),
    (
        "class C { [make()] = 1; }",
        335,
        10,
        18,
        "class C { [Symbol.iterator] = 1; }",
    ),
    (
        "class C { [\"a\" + \"b\"]: number; }",
        335,
        10,
        21,
        "class C { [-1]: number; }",
    ),
    (
        "interface I { [make()]: T; }",
        336,
        14,
        22,
        "interface I { [a.b]: T; }",
    ),
    (
        "interface I { [make()](): T; }",
        336,
        14,
        22,
        "interface I { [\"k\"](): T; }",
    ),
    (
        "type X = { [make()]: T };",
        337,
        11,
        19,
        "type X = { [a]: T };",
    ),
    (
        "type X = { [(a)](): T };",
        337,
        11,
        16,
        "type X = { [1](): T };",
    ),
    (
        "declare class C { [make()](): T; }",
        338,
        18,
        26,
        "declare class C { [a.b](): T; }",
    ),
    (
        "class C { [make()](): T; }",
        339,
        10,
        18,
        "class C { [make()](): T { return x; } }",
    ),
    (
        "export import a from \"m\";",
        340,
        0,
        6,
        "import a from \"m\";",
    ),
    ("declare export = x;", 341, 0, 7, "export = x;"),
    ("export declare export = x;", 341, 0, 6, "export = x;"),
    (
        "({ public get x() { return 1; } });",
        342,
        3,
        9,
        "({ get x() { return 1; } });",
    ),
    (
        "interface I { get x() { return 1 } }",
        343,
        22,
        34,
        "interface I { get x(): number }",
    ),
    (
        "type X = { set x(v) { } };",
        343,
        20,
        23,
        "type X = { set x(v) };",
    ),
    ("if (x) type T = U;", 344, 12, 13, "if (x) { type T = U; }"),
    (
        "while (x) a: interface I {}",
        344,
        23,
        24,
        "a: interface I {}",
    ),
    ("var f = (x)\n  => x;", 345, 14, 16, "var f = (x) =>\n  x;"),
    (
        "var f = (x): T /*\n*/ => x;",
        345,
        21,
        23,
        "var f = (\nx): T => x;",
    ),
    ("var f = x\n=> x;", 345, 10, 12, "var f = x => x;"),
    ("if (x);", 346, 6, 7, "if (x) {} else;"),
    (
        "try {} catch (e = 1) {}",
        347,
        18,
        19,
        "try {} catch (e) {}",
    ),
    ("class {}", 348, 0, 5, "export default class {}"),
    ("export class {}", 348, 0, 6, "export class C {}"),
    ("x as const;", 349, 0, 1, "(-1) as const;"),
    ("(a ? 1 : 0) as const;", 349, 0, 11, "[a ? 1 : 0] as const;"),
    (
        "class C { x: { #y: T } }",
        350,
        15,
        17,
        "class C { x: { y: T } }",
    ),
    ("type X = { #x(): T };", 351, 11, 18, "type X = { x(): T };"),
];

#[test]
fn computed_names_and_misplaced_forms_report_the_first_offending_range() {
    for &(bad, priority, start, stop, good) in ROWS {
        for kind in [FileKind::Ts, FileKind::Tsx] {
            let Err(Error::Violation(hit)) = read(bad.as_bytes(), kind, 256, 64) else {
                panic!("expected checked refusal for {bad}");
            };
            let found = (hit.priority, hit.span.start, hit.span.stop);
            assert_eq!(found, (priority, start, stop), "{bad}");
            assert!(read(good.as_bytes(), kind, 256, 64).is_ok(), "{good}");
        }
    }
}
