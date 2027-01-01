"""Audit Rust 2024 parse-only decisions, including deeply nested inputs."""

import argparse
import csv
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from oracle import compiler, read_rows, require, validate_tree

INVENTORY = Path(__file__).resolve().parents[2] / "crates/seedbed_rust/grammar/sources.tsv"


@dataclass(frozen=True)
class Case:
    rule: str
    source: str
    rustc_accepts: bool
    difference: tuple[int, int] | str | None = None


def syntax():
    for rule, body in [("Module.1", ";"), ("Module.2", " {}")]:
        for visibility in ("", "pub ", "pub(crate) "):
            yield Case(rule, visibility + "mod foo" + body, True)
            yield Case(rule, visibility + "unsafe mod foo" + body, True)
            yield Case(rule, visibility + "unsafe unsafe mod foo" + body, False)
        for safety in ("", "unsafe "):
            item = safety + "mod m" + body
            for template in ("fn f(){%s}", "mod outer {%s}"):
                yield Case(rule, template % item, True)
            for template in ("trait X {%s}", "impl X {%s}", 'unsafe extern "C" {%s}'):
                yield Case(rule, template % item, False)

    for owner in ("trait T", "impl T", "extern"):
        foreign = owner == "extern"
        rule = "ExternalItem.1" if foreign else "AssociatedItem.1"
        for item, ok in [
            ("m!();", True), ("m!{}", True), ("type X;", True),
            ("fn f();" if foreign else "fn f(){}", True),
            ("static X:u8;", foreign), ("const A:u8;", not foreign),
            ("struct S;", False), ("enum E {}", False), ("union U {x:u8}", False),
            ("use a;", False), ("extern crate core;", False), ("extern {}", False),
            ("trait Q {}", False), ("impl T {}", False), ("macro_rules! m { () => {} }", False),
        ]:
            yield Case(rule, f"{owner} {{ {item} }}", ok)
    yield Case("AssociatedItem.1", "trait T { fn f(){ struct S; } }", True)
    for rule, head, body in [
        ("TypeAlias.1", "type T", "u8"),
        ("ConstantItem.1", "const A:i32", "1"),
        ("StaticItem.1", "static X:i32", "2"),
    ]:
        for suffix, ok in [(";", True), (f" = {body};", True), (" = ;", False), ("", False)]:
            yield Case(rule, head + suffix, ok)

    for rule, template in [
        ("TypeParam.1", "trait X<T: %s> {}"),
        ("TypeBoundWhereClauseItem.1", "fn f<T>() where T: %s {}"),
        ("TypeAlias.1", "trait X {type T: %s;}"),
        ("TypeParamBounds.1", "type T = A + %s;"),
        ("TraitObjectType.1", "type T = dyn %s;"),
    ]:
        for bound in ("", "Send", "Send +", "for<'a> Fn(&'a i32) +"):
            yield Case(rule, template % bound, True)
        yield Case(rule, template % "?", False)
    yield Case("TraitObjectType.1", "type T = A<B<dyn Send +>>;", True)
    yield Case("TraitObjectType.1", "type T = dyn Send + ?;", False)
    yield Case("TypeParam.1", "trait X<T: /* empty */ > { type Item: ; }", True)

    for rule, template in [
        ("IfExpression.1", "fn f(){ if %s {} }"),
        ("PredicateLoopExpression.1", "fn f(){ while %s {} }"),
        ("MatchArmGuard.1", "fn f(){ match t { p if %s => 0, _=>1 } }"),
    ]:
        for condition in ("let x=a", "let x=(a || b)", "a && let x=b", "let x=a && let y=b"):
            yield Case(rule, template % condition, True)
        for condition in ("(let x=a)", "a && (let x=b)", "f(let x=a)", "let x=a || b",
                          "a || let x=b", "let x=a && b || c", "a || (b && let x=y)"):
            yield Case(rule, template % condition, False)
    yield Case("LetStatement.1", "fn f(){ let _ = x; }", True)
    yield Case("LetStatement.1", "fn f(){ let _ = let x=a; }", False)
    yield Case("LetStatement.1", "fn f(){ let _ = (let x=a); }", False)
    yield Case("IfExpression.1", "fn f(){ if #[cfg(x)] let x=a {} }", True)
    yield Case("IfExpression.1", "fn f(){ if let x=a && #[cfg(x)] let y=b {} }", True)
    yield Case("IfExpression.1", "fn f(){ if a || #[cfg(x)] let y=b {} }", False)
    yield Case("ArithmeticOrLogicalExpression.1", "fn f(){ let _ = a + #[cfg(x)] b; }", True)
    yield Case("ArithmeticOrLogicalExpression.1", "fn f(){ let _ = a + #[cfg(x)] b * c; }", True)
    yield Case("ArithmeticOrLogicalExpression.1", "fn f(){ let _ = a + #[cfg(x)]; }", False)

    for suffix in ("[0]", ".foo()", "?", ".field", ".await"):
        yield Case("TypeCastExpression.1", f"fn f(){{ let _ = x as u32{suffix}; }}", False)
        yield Case("TypeCastExpression.1", f"fn f(){{ let _ = (x as u32){suffix}; }}", True)
    for body, ok in [("..", True), ("x, ..", True), ("..base", True), ("..,", False)]:
        yield Case("StructExpression.1", f"fn f(){{ let _ = Foo {{ {body} }}; }}", ok)
    for init in ("a && b", "a || b", "{ v }", "if a { b } else { c }", "m!{} /* gap */"):
        for value, ok in [(init, False), (f"({init})", True)]:
            yield Case("LetStatement.g2.2", f"fn f() {{ let Some(x) = {value} else {{ return }}; }}", ok)


def nesting():
    for rule, former_limit, prefix, opening, atom, closing, suffix in [
        ("GroupedExpression.1", 253, "fn f(){", "(", "x", ")", ";}"),
        ("NegationExpression.2", 253, "fn f(){", "!", "true", "", ";}"),
        ("ReferenceType.1", 254, "type T=", "&", "u8", "", ";"),
        ("ReferencePattern.1", 254, "fn f(", "&", "x", "", ":u8){}"),
        ("GenericArgs.2", 127, "type T=", "A<", "u8", ">", ";"),
        ("BlockExpression.1", 127, "fn f(){", "{", "", "}", "}"),
        ("Module.2", 256, "", "mod m{", "", "}", ""),
        ("DelimTokenTree.1", 254, "m!{", "(", "", ")", "}"),
        ("UseTree.2", 254, "use ", "{", "a", "}", ";"),
    ]:
        for n in (former_limit, former_limit + 1, 2 * former_limit + 1):
            source = prefix + opening * n + atom + closing * n + suffix
            yield Case(rule, source, True)


def compare(case, driver, path):
    ok = compiler(case.source, "-Zparse-crate-root-only") is not None
    require(ok == case.rustc_accepts, ("unexpected rustc decision", case))
    size = path.write_bytes(case.source.encode())
    tree, diagnostic = read_rows(driver, path, 4)
    if diagnostic is None:
        validate_tree(tree, size)
        return None if ok else "accepted"
    if diagnostic[0] == 6 or ok:
        return diagnostic
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree")
    parser.add_argument("--strict", action="store_true", help="fail on every disagreement")
    args = parser.parse_args()
    with INVENTORY.open(encoding="utf-8") as file:
        rules = {row["id"] for row in csv.DictReader(file, delimiter="\t")}
    counts = Counter()
    seen = set()
    with tempfile.TemporaryDirectory() as folder:
        for case in [*syntax(), *nesting()]:
            require(case.rule in rules, ("unknown Reference alternative", case.rule))
            require(case.source not in seen, ("duplicate source", case))
            seen.add(case.source)
            difference = compare(case, args.tree, Path(folder) / "case.rs")
            require(difference == case.difference, ("changed comparison", case, difference))
            if difference is None:
                counts["agree"] += 1
                continue
            example = repr(case.source)
            if difference == "accepted":
                counts["extra"] += 1
            elif difference[0] == 6:
                counts["depth"] += 1
                example = f"{len(case.source.encode())} bytes"
            else:
                counts["missing"] += 1
            print(f"{case.rule} rustc={'accept' if case.rustc_accepts else 'reject'} "
                  f"tree={difference} {example}")
    print(f"{len(seen)} cases, {counts['agree']} agree, {counts['extra']} accepted only by Rattle, "
          f"{counts['missing']} rejected only by Rattle for syntax, {counts['depth']} depth limits")
    if args.strict and counts["agree"] != len(seen):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
