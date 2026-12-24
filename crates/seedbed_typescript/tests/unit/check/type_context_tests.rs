#[path = "type_choice.rs"]
mod cases;

use super::marks;
use cases::{accept, reject};

#[test]
fn mapped_type_reports_first_additional_member() {
    reject(
        "type M = { [K in T]?: U; /*🟢*/ run(): void };",
        "run(): void",
        marks::emit_mapped_member,
    );
    reject(
        "type M = { [K in T]: U; extra: V; last: W };",
        "extra",
        marks::emit_mapped_member,
    );
    accept("type M = { [K in T]: U } & { extra: V; last: W };");
}

#[test]
fn mapped_property_reports_first_member_of_owner() {
    reject(
        "interface I { [K in T]: U }",
        "[K in T]",
        marks::emit_mapped_property,
    );
    reject(
        "class C { public /*π*/ constructor() {} [K in T]: U; }",
        "public /*π*/ constructor",
        marks::emit_mapped_property,
    );
    reject(
        "class C { run() {} [K in T]: U; }",
        "run",
        marks::emit_mapped_property,
    );
    accept("interface I { [K: string]: U }");
    accept("class C { run() {} [key]: U; }");
}

#[test]
fn infer_needs_an_enclosing_extends_operand() {
    reject(
        "type R<T> = T extends string ? infer U : never;",
        "infer U",
        marks::emit_infer,
    );
    accept("type R<T> = T extends [(infer U)[]] ? U : never;");
    accept("type R<T> = T extends (A extends B ? infer U : never) ? U : never;");
}
