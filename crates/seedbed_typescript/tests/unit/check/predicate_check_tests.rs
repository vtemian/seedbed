#[path = "type_choice.rs"]
mod cases;

use super::marks;
use cases::{accept, reject};

#[test]
fn predicate_requires_a_return_position_or_this_receiver() {
    reject("type P = this is T;", "this is T", marks::emit_placement);
    accept("interface I { check(): this is T; }");
    accept("type P = (x: T) => asserts x;");
}

#[test]
fn rest_must_be_the_last_direct_match() {
    reject(
        "type P = (...xs: any[]) => xs is string[];",
        "xs",
        marks::emit_rest,
    );
    accept("type P = (xs: any[]) => xs is string[];");
    accept("interface I { (x: any, ...ys: any[]): asserts x; }");
}

#[test]
fn predicate_binding_follows_only_names_and_elements() {
    reject(
        r"interface I { check({a: [, {x: \u0076alue}]}: any): value is string; }",
        "value",
        marks::emit_binding,
    );
    reject(
        "type P = ({key: value}: T) => asserts key;",
        "key",
        marks::emit_missing,
    );
    accept(r"type P = ({key: x}: T, \u0078: T) => x is U;");
    accept(r"type P = (x: T) => \u0078 is U;");
}
