#[path = "type_choice.rs"]
mod cases;

use super::marks;
use cases::{accept, reject};

#[test]
fn operator_needs_an_immediate_operand() {
    reject("type A = readonly (A[]);", "readonly", marks::emit_readonly);
    reject(
        "declare const key: unique (symbol);",
        "(symbol)",
        marks::emit_symbol,
    );
    accept("type A = readonly [number, string];");
    accept("type A = readonly number[];");
    accept("type A = keyof (number[]);");
    accept("declare const key: (unique symbol);");
}

#[test]
fn unique_looks_out_through_parentheses_to_declaration_list_and_statement() {
    reject(
        "const {key}: unique symbol = obj;",
        "unique symbol",
        marks::emit_binding,
    );
    reject(
        "for (const key: unique symbol = Symbol();;) {}",
        "unique symbol",
        marks::emit_variable,
    );
    reject(
        "let key: (((unique symbol))) = Symbol();",
        "key",
        marks::emit_constant,
    );
    reject(
        "type A = (unique symbol);",
        "unique symbol",
        marks::emit_placement,
    );
    accept("const key: (((unique symbol))) = Symbol();");
    accept("const {key}: {readonly key: unique symbol} = obj;");
}

#[test]
fn unique_distinguishes_property_signatures_from_class_properties() {
    reject(
        "class C { readonly key: unique symbol; }",
        "key",
        marks::emit_class_property,
    );
    reject(
        "class C { static key: (unique symbol); }",
        "key",
        marks::emit_class_property,
    );
    reject(
        "interface I { key: (unique symbol); }",
        "key",
        marks::emit_property,
    );
    accept("class C { static readonly key: unique symbol; }");
    accept("interface I { readonly key: unique symbol; }");
}
