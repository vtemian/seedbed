use crate::full::FileKind;
use crate::full::checked::{Error, read};

type Row = (&'static str, usize, usize, usize, &'static str, FileKind);

fn compare(rows: &[Row]) {
    for &(bad, priority, start, stop, good, kind) in rows {
        let Err(Error::Violation(hit)) = read(bad.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {bad}");
        };
        assert_eq!(
            (hit.priority, hit.span.start, hit.span.stop),
            (priority, start, stop),
            "{bad}"
        );
        let answer = read(good.as_bytes(), kind, 256, 64);
        assert!(answer.is_ok(), "{good}");
    }
}

const MODIFIER: &[Row] = &[
    (
        "function f() { export class C {} }",
        136,
        15,
        21,
        "function f() { abstract class C {} }",
        FileKind::Ts,
    ),
    (
        "class C { public static {} }",
        136,
        10,
        16,
        "class C { static {} }",
        FileKind::Ts,
    ),
    (
        "class C { readonly readonly x = 0; }",
        137,
        19,
        27,
        "class C { readonly x = 0; }",
        FileKind::Ts,
    ),
    (
        "class C { public private get x() { return 1; } }",
        138,
        17,
        24,
        "class C { private get x() { return 1; } }",
        FileKind::Ts,
    ),
    (
        "class C { static public get x() { return 1; } }",
        139,
        17,
        23,
        "class C { public static get x() { return 1; } }",
        FileKind::Ts,
    ),
    (
        "class C { readonly static x = 1; }",
        139,
        19,
        25,
        "class C { static readonly x = 1; }",
        FileKind::Ts,
    ),
    (
        "abstract class C { abstract static get x(): number; }",
        140,
        28,
        34,
        "abstract class C { abstract get x(): number; }",
        FileKind::Ts,
    ),
    (
        "class C { readonly accessor x = 1; }",
        140,
        19,
        27,
        "class C { accessor x = 1; }",
        FileKind::Ts,
    ),
    (
        "namespace N { export default class C {} }",
        141,
        21,
        28,
        "namespace N { export class C {} }",
        FileKind::Ts,
    ),
    (
        "class C { abstract get x(): number; }",
        142,
        10,
        18,
        "abstract class C { abstract get x(): number; }",
        FileKind::Ts,
    ),
    (
        "class C { abstract x: number; }",
        142,
        10,
        18,
        "abstract class C { abstract x: number; }",
        FileKind::Ts,
    ),
    (
        "class C { public get #x() { return 1; } }",
        143,
        10,
        16,
        "class C { get #x() { return 1; } }",
        FileKind::Ts,
    ),
    (
        "class C { declare #x: number; }",
        144,
        10,
        17,
        "class C { #x: number; }",
        FileKind::Ts,
    ),
    (
        "class C { async get x() { return 1; } }",
        145,
        10,
        15,
        "class C { get x() { return 1; } }",
        FileKind::Ts,
    ),
    (
        "declare class C { async m(): void; }",
        146,
        18,
        23,
        "declare class C { m(): void; }",
        FileKind::Ts,
    ),
    (
        "class C { static constructor() {} }",
        147,
        10,
        16,
        "class C { constructor() {} }",
        FileKind::Ts,
    ),
    (
        "class C { async constructor() {} }",
        147,
        10,
        15,
        "class C { async m() {} }",
        FileKind::Ts,
    ),
    (
        "function f(static x: number) {}",
        148,
        11,
        17,
        "function f(x: number) {}",
        FileKind::Ts,
    ),
    (
        "class C { m(async x: number) {} }",
        148,
        12,
        17,
        "class C { async m(x: number) {} }",
        FileKind::Ts,
    ),
];

#[test]
fn modifier_cases() {
    compare(MODIFIER);
}

const MEMBER: &[Row] = &[
    (
        "class C { const value = 1; }",
        149,
        16,
        21,
        "class C { readonly value = 1; }",
        FileKind::Ts,
    ),
    (
        "class C { const run() {} }",
        149,
        16,
        19,
        "class C { const() {} }",
        FileKind::Ts,
    ),
    (
        "class C { readonly get x() { return 1; } }",
        150,
        10,
        18,
        "class C { get x() { return 1; } }",
        FileKind::Ts,
    ),
    (
        "interface I { readonly m(): void; }",
        150,
        14,
        22,
        "interface I { readonly m: () => void; }",
        FileKind::Ts,
    ),
    (
        "class C { accessor m() {} }",
        151,
        10,
        18,
        "class C { accessor m = 1; }",
        FileKind::Ts,
    ),
    (
        "abstract function f() {}",
        152,
        0,
        8,
        "abstract class C { abstract f(): void; }",
        FileKind::Ts,
    ),
    (
        "interface I { public x: number; }",
        153,
        14,
        20,
        "interface I { readonly x: number; }",
        FileKind::Ts,
    ),
    (
        "type T = { static m(): void; };",
        153,
        11,
        17,
        "type T = { m(): void; };",
        FileKind::Ts,
    ),
    (
        "class C { export x = 1; }",
        154,
        10,
        16,
        "export class C { x = 1; }",
        FileKind::Ts,
    ),
    (
        "class C { declare m(): void; }",
        154,
        10,
        17,
        "declare class C { m(): void; }",
        FileKind::Ts,
    ),
    (
        "public class C {}",
        155,
        0,
        6,
        "export class C {}",
        FileKind::Ts,
    ),
    (
        "namespace N { static function f() {} }",
        155,
        14,
        20,
        "namespace N { export function f() {} }",
        FileKind::Ts,
    ),
];

#[test]
fn member_cases() {
    compare(MEMBER);
}

const PLACEMENT: &[Row] = &[
    (
        "{ import \"m\"; }",
        217,
        2,
        8,
        "import \"m\";",
        FileKind::Ts,
    ),
    (
        "{ import A = N.A; }",
        217,
        2,
        8,
        "namespace M { import A = N.A; }",
        FileKind::Ts,
    ),
    ("{ export {}; }", 218, 2, 8, "export {};", FileKind::Ts),
    (
        "{ export = x; }",
        219,
        2,
        8,
        "declare module \"m\" { const x: number; export = x; }",
        FileKind::Ts,
    ),
    (
        "{ export default 1; }",
        220,
        2,
        8,
        "export default 1;",
        FileKind::Ts,
    ),
    (
        "{ namespace N {} }",
        221,
        2,
        11,
        "namespace M { namespace N {} }",
        FileKind::Ts,
    ),
    (
        "{ module \"m\" {} }",
        222,
        2,
        8,
        "declare module \"m\" {}",
        FileKind::Ts,
    ),
    ("module M {}", 223, 7, 8, "namespace M {}", FileKind::Ts),
];

#[test]
fn placement_cases() {
    compare(PLACEMENT);
}

const NAMESPACE: &[Row] = &[
    (
        "namespace N { import \"pkg\"; }",
        241,
        21,
        26,
        "declare module \"lib\" { import \"pkg\"; }",
        FileKind::Ts,
    ),
    (
        "namespace N { import X = require(\"pkg\"); }",
        241,
        33,
        38,
        "namespace N { import X = A.B; }",
        FileKind::Ts,
    ),
    (
        "declare namespace N { import {x} from \"pkg\"; }",
        241,
        38,
        43,
        "declare module \"lib\" { import {x} from \"pkg\"; }",
        FileKind::Ts,
    ),
    (
        "namespace N { export * from \"pkg\"; }",
        242,
        28,
        33,
        "export * from \"pkg\";",
        FileKind::Ts,
    ),
    (
        "declare namespace N { export {x} from \"pkg\"; }",
        242,
        38,
        43,
        "declare module \"lib\" { export {x} from \"pkg\"; }",
        FileKind::Ts,
    ),
    (
        "namespace N { export {}; }",
        243,
        14,
        24,
        "declare namespace N { export {}; }",
        FileKind::Ts,
    ),
    (
        "namespace N { const x = 1; export {x}; }",
        243,
        27,
        38,
        "namespace N { export const x = 1; }",
        FileKind::Ts,
    ),
    (
        "namespace N { export = x; }",
        244,
        14,
        25,
        "declare module \"lib\" { const x: number; export = x; }",
        FileKind::Ts,
    ),
    (
        "namespace N { export default 1; }",
        245,
        14,
        31,
        "export default 1;",
        FileKind::Ts,
    ),
    (
        "namespace N { export as namespace Lib; }",
        246,
        14,
        38,
        "namespace N { export interface Lib {} }",
        FileKind::Ts,
    ),
    (
        "export as namespace Lib;",
        247,
        0,
        24,
        "export namespace Lib {}",
        FileKind::Ts,
    ),
    (
        "export as namespace Lib;",
        247,
        0,
        24,
        "export {}; export as namespace Lib;",
        FileKind::Dts,
    ),
    (
        "export {}; export as namespace Lib;",
        248,
        11,
        35,
        "export {}; export namespace Lib {}",
        FileKind::Ts,
    ),
];

#[test]
fn namespace_cases() {
    compare(NAMESPACE);
}

const IMPORT_CLAUSE: &[Row] = &[
    (
        "import type A, { B } from \"m\";",
        249,
        7,
        20,
        "import A, { type B } from \"m\";",
        FileKind::Ts,
    ),
    (
        "import type A, * as ns from \"m\";",
        249,
        7,
        22,
        "import type * as ns from \"m\";",
        FileKind::Ts,
    ),
    (
        "import defer A from \"m\";",
        250,
        7,
        14,
        "import defer from \"m\";",
        FileKind::Ts,
    ),
    (
        "import defer { A } from \"m\";",
        251,
        7,
        18,
        "import defer * as ns from \"m\";",
        FileKind::Ts,
    ),
    (
        "import type { type A as B } from \"m\";",
        252,
        14,
        18,
        "import type { A as B } from \"m\";",
        FileKind::Ts,
    ),
    (
        "export type { type A } from \"m\";",
        253,
        14,
        18,
        "export { type A } from \"m\";",
        FileKind::Ts,
    ),
    (
        "import type A = N.A;",
        254,
        0,
        20,
        "import type A = require(\"m\");",
        FileKind::Ts,
    ),
    (
        "export { \"a-b\" as A };",
        255,
        9,
        14,
        "export { \"a-b\" as A } from \"m\";",
        FileKind::Ts,
    ),
    (
        "declare import { A } from \"m\";",
        256,
        0,
        7,
        "import { A } from \"m\";",
        FileKind::Ts,
    ),
    (
        "declare import A = N.A;",
        256,
        0,
        7,
        "import A = N.A;",
        FileKind::Ts,
    ),
];

#[test]
fn import_clause_cases() {
    compare(IMPORT_CLAUSE);
}

const IMPORT_ARGUMENT: &[Row] = &[
    (
        "import X from source();",
        257,
        14,
        22,
        "import X from \"pkg\";",
        FileKind::Ts,
    ),
    (
        "import X = require(name);",
        257,
        19,
        23,
        "import X = require(\"pkg\");",
        FileKind::Ts,
    ),
    (
        "export {x} from source;",
        257,
        16,
        22,
        "export {x} from \"pkg\";",
        FileKind::Ts,
    ),
    (
        "type A = import(T).X;",
        258,
        16,
        17,
        "type A = import(\"pkg\").X;",
        FileKind::Ts,
    ),
    (
        "type A = typeof import((\"pkg\")).x;",
        258,
        23,
        30,
        "type A = typeof import(\"pkg\").x;",
        FileKind::Ts,
    ),
    (
        "type A = import(`pkg`);",
        258,
        16,
        21,
        "import(`pkg`);",
        FileKind::Ts,
    ),
    (
        "import<T>(\"pkg\");",
        259,
        0,
        16,
        "import(\"pkg\");",
        FileKind::Ts,
    ),
    (
        "import.defer<T>(\"pkg\");",
        259,
        0,
        22,
        "import.defer(\"pkg\");",
        FileKind::Ts,
    ),
    ("import();", 260, 0, 8, "import(name);", FileKind::Ts),
    (
        "import(\"pkg\", {}, extra);",
        260,
        0,
        24,
        "import(\"pkg\", {},);",
        FileKind::Ts,
    ),
    (
        "import.defer();",
        260,
        0,
        14,
        "import.defer(\"pkg\", {});",
        FileKind::Ts,
    ),
    (
        "import(...args);",
        261,
        7,
        14,
        "import(args[0]);",
        FileKind::Ts,
    ),
    (
        "import(\"pkg\", ...opts);",
        261,
        14,
        21,
        "import(\"pkg\", opts);",
        FileKind::Ts,
    ),
];

#[test]
fn import_argument_cases() {
    compare(IMPORT_ARGUMENT);
}

const AMBIENT: &[Row] = &[
    ("class C {}", 224, 0, 5, "declare class C {}", FileKind::Dts),
    (
        "interface I {} type A = I; const x: A;",
        224,
        27,
        32,
        "interface I {} type A = I; export const x: A;",
        FileKind::Dts,
    ),
    (
        "declare function f() {}",
        225,
        21,
        22,
        "declare function f(): void;",
        FileKind::Ts,
    ),
    (
        "declare class C { m() {} }",
        225,
        22,
        23,
        "declare class C { m(): void; }",
        FileKind::Ts,
    ),
    (
        "declare namespace N { run(); }",
        226,
        22,
        25,
        "namespace N { run(); }",
        FileKind::Ts,
    ),
    (
        "declare module \"pkg\" { if (x) {} }",
        226,
        23,
        25,
        "declare module \"pkg\" { function run(): void; }",
        FileKind::Ts,
    ),
    (
        "declare let x = -1;",
        227,
        16,
        18,
        "declare const x = -1;",
        FileKind::Ts,
    ),
    (
        "declare const x: number = 1;",
        227,
        26,
        27,
        "declare const x: number;",
        FileKind::Ts,
    ),
    (
        "declare class C { readonly x: number = 1; }",
        227,
        39,
        40,
        "declare class C { readonly x = 1; }",
        FileKind::Ts,
    ),
    (
        "declare const x = +1;",
        228,
        18,
        20,
        "declare const x = -1;",
        FileKind::Ts,
    ),
    (
        "declare class C { readonly x = make(); }",
        228,
        31,
        37,
        "declare class C { readonly x = -1n; }",
        FileKind::Ts,
    ),
    (
        "declare namespace N { const x = 1 + 2; }",
        228,
        32,
        37,
        "declare namespace N { const x = false; }",
        FileKind::Ts,
    ),
    (
        "declare namespace N { declare class C {} }",
        229,
        22,
        29,
        "declare namespace N { class C {} }",
        FileKind::Ts,
    ),
    (
        "declare module \"pkg\" { export = make(); }",
        230,
        32,
        38,
        "declare module \"pkg\" { export = api.value; }",
        FileKind::Ts,
    ),
    (
        "declare module \"pkg\" { export default 42; }",
        230,
        38,
        40,
        "declare module \"pkg\" { export default value; }",
        FileKind::Ts,
    ),
];

#[test]
fn ambient_cases() {
    compare(AMBIENT);
}
