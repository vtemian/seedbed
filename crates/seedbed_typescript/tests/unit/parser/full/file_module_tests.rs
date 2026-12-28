use super::{Items, K, Node, NodeId, Parser, Selection, Word, indicator, select, spells};
use crate::error::ParseError;
use crate::parser::full::file::{FileKind, FirstElement, first_pass};
use crate::parser::full::{Context, Parsed};
use crate::text::Span;
use crate::token::{Mode, TokenKind};
use alloc::vec;

fn selected(src: &[u8]) -> (Parser, Selection) {
    let Ok(pass) = first_pass(src, FileKind::Ts, 256) else {
        panic!("first pass failed");
    };
    let choice = select(src, &pass.state, &pass.entries);
    (pass.state, choice)
}

#[test]
fn first_explicit_statement_beats_earlier_nested_meta() {
    let (state, choice) = selected(b"f(import.meta); export const x = 1; import 'later';");
    let Some(node) = choice.indicator.and_then(|id| state.node(id)) else {
        panic!("missing indicator");
    };
    assert!(matches!(node.kind, K::ModifiedDeclaration(..)));
    assert_eq!(node.span.start, 16);
    assert!(!choice.possible);
    assert_eq!(choice.candidates, [false, false, false]);
}

#[test]
fn import_equals_only_counts_external_targets_or_exports() {
    let (_, local) = selected(b"import X = N.X;");
    assert!(local.indicator.is_none());
    let (_, exposed) = selected(b"export import X = N.X;");
    assert!(exposed.indicator.is_some());
    let (_, external) = selected(b"import X = require('lib');");
    assert!(external.indicator.is_some());
}

#[test]
fn await_flags_remain_local_to_scope_and_field() {
    let (_, flags) =
        selected(b"obj.await; const await=x; ({await: value}); function f(){await(x);} await(x);");
    assert!(flags.possible);
    assert_eq!(flags.candidates, [false, false, false, false, true]);
}

fn push(s: &mut Parser, kind: K, span: Span, active: bool) -> Parsed {
    let mut context = Context::root();
    context.await_context = active;
    let Ok(item) = s.push(Node {
        span,
        context,
        kind,
    }) else {
        panic!("expected an available slot");
    };
    item
}

fn element(item: Parsed) -> FirstElement {
    FirstElement {
        item,
        start: item.span.start,
        tokens: Span { start: 0, stop: 0 },
        diagnostic: None,
    }
}

fn meta(state: &mut Parser, name: NodeId, span: Span) -> Parsed {
    push(
        state,
        K::MetaProperty {
            keyword: TokenKind::KwImport,
            name,
        },
        span,
        false,
    )
}

#[test]
fn reachable_meta_is_in_preorder_even_if_await_is_hidden() {
    let src = br"m\u0065ta";
    let span = Span {
        start: 0,
        stop: src.len(),
    };
    let mut state = Parser::empty(Mode::Ts);
    let name = push(&mut state, K::Identifier, span, false).id;
    let _unreachable = meta(&mut state, name, span);
    let later = meta(&mut state, name, span);
    let earlier = meta(&mut state, name, span);
    let hidden = push(&mut state, K::LiteralType(earlier.id), span, false);
    let result = select(src, &state, &[element(hidden), element(later)]);
    assert_eq!(result.indicator.map(|i| i.0), Some(earlier.id.0));
    assert!(!result.possible);
}

#[test]
fn escaped_names_and_saved_failures_match_await_candidates() {
    let src = br"\u{61}wait";
    let span = Span {
        start: 0,
        stop: src.len(),
    };
    let mut state = Parser::empty(Mode::Ts);
    let active = push(&mut state, K::Identifier, span, true);
    let ordinary = push(&mut state, K::Identifier, span, false);
    let name = push(&mut state, K::SingleParameter(ordinary.id), span, false);
    let mut retry = element(name);
    retry.diagnostic = Some(ParseError::SyntaxError { offset: 0 });
    let items = [element(name), element(active), element(ordinary), retry];
    let choice = select(src, &state, &items);
    assert_eq!(choice.candidates, [false, false, true, true]);
    assert!(choice.possible);
    assert!(select(src, &state, &[retry]).possible);
    assert!(!select(src, &state, &[element(name)]).possible);
    assert!(!spells(b"awaitx", Span { start: 0, stop: 6 }, Word::Await));
    assert!(!spells(br"\u0", Span { start: 0, stop: 3 }, Word::Await));
}

fn deferred_hints(src: &[u8], stop: usize, mode: Mode) -> (bool, bool) {
    let mut state = Parser::empty(mode);
    let span = Span { start: 0, stop };
    let name = push(&mut state, K::Identifier, Span { start: 7, stop }, false);
    let property = meta(&mut state, name.id, span);
    let hints = super::scan(src, &state).hints(property.id, mode);
    (hints.dynamic, hints.import_meta)
}

#[test]
fn defer_uses_the_goal_and_dialect_of_the_original_file() {
    let boundary = br"import.de\u0066er".len();
    let src = br"import.de\u0066er /*gap*/ </X>";
    assert_eq!(deferred_hints(src, boundary, Mode::Ts), (true, false));
    assert_eq!(deferred_hints(src, boundary, Mode::Tsx), (false, false));
    for mode in [Mode::Ts, Mode::Tsx] {
        assert_eq!(deferred_hints(b"import.defer (", 12, mode), (true, false));
        assert_eq!(deferred_hints(b"import.defer <<", 12, mode), (false, false));
        assert_eq!(deferred_hints(b"import.defer /*", 12, mode), (false, false));
        assert_eq!(deferred_hints(b"import.metadata", 15, mode), (false, true));
    }
}

#[test]
fn direct_hints_exclude_other_roots_and_probe_results() {
    let src = b"x < import.meta; type T = typeof import('m').N; obj.import;";
    let Ok(pass) = first_pass(src, FileKind::Ts, 256) else {
        panic!("first pass failed");
    };
    let table = super::scan(src, &pass.state);
    let [a, b, c] = pass.entries.as_slice() else {
        panic!("expected three statements");
    };
    let relation = table.hints(a.item.id, Mode::Ts);
    assert!(relation.import_meta && !relation.dynamic);
    let query = table.hints(b.item.id, Mode::Ts);
    assert!(query.dynamic && !query.import_meta);
    let property = table.hints(c.item.id, Mode::Ts);
    assert!(!property.dynamic && !property.import_meta);
}

#[test]
fn direct_hints_cross_function_boundaries_but_skip_abandoned_slots() {
    let src = b"export function f(){ return import('m'); } new.target;";
    let Ok(mut pass) = first_pass(src, FileKind::Ts, 256) else {
        panic!("first pass failed");
    };
    let span = Span { start: 0, stop: 6 };
    let name = push(&mut pass.state, K::Identifier, span, false);
    let abandoned = meta(&mut pass.state, name.id, span);
    let table = super::scan(src, &pass.state);
    assert!(table.hints(abandoned.id, Mode::Ts).import_meta);
    let declaration = table.hints(pass.entries[0].item.id, Mode::Ts);
    assert!(declaration.dynamic && !declaration.import_meta);
    let target = table.hints(pass.entries[1].item.id, Mode::Ts);
    assert!(!target.dynamic && !target.import_meta);
}

#[test]
fn explicit_modules_only_count_at_the_top_level() {
    let statements: &[&[u8]] = &[
        b"namespace N { export let x:T; }",
        b"export as namespace Lib;",
        b"import('m');",
        b"import.defer;",
        b"import.metadata;",
        b"new.meta;",
    ];
    for &source in statements {
        let (_, flags) = selected(source);
        assert!(flags.indicator.is_none());
    }
    let (state, choice) = selected(br"namespace N { import.\u{6d}eta; }");
    let Some(node) = choice.indicator.and_then(|id| state.node(id)) else {
        panic!("missing nested meta-property");
    };
    assert!(matches!(node.kind, K::MetaProperty { .. }));
    assert_eq!(node.span.start, 14);
}

#[test]
fn computed_names_and_jsx_expression_children_propagate_await() {
    let source = b"({[await]:x}); obj[await]; type X=await; <await/>; <A>{import.meta}</A>;";
    let Ok(pass) = first_pass(source, FileKind::Tsx, 256) else {
        panic!("first pass failed");
    };
    let choice = select(source, &pass.state, &pass.entries);
    assert!(choice.possible);
    assert_eq!(choice.candidates, [true, true, false, true, false]);
    let Some(node) = choice.indicator.and_then(|id| pass.state.node(id)) else {
        panic!("missing JSX meta-property");
    };
    assert!(matches!(node.kind, K::MetaProperty { .. }));
}

#[test]
fn final_indicator_uses_only_the_chosen_roots() {
    let source = b"import.meta; import.meta; export {};";
    let Ok(pass) = first_pass(source, FileKind::Ts, 256) else {
        panic!("first pass failed");
    };
    let [a, b, explicit] = pass.entries.as_slice() else {
        panic!("expected three statements");
    };
    let mut statements = Items {
        span: Span {
            start: 0,
            stop: pass.stop,
        },
        values: vec![],
        trailing_comma: false,
    };
    assert!(indicator(source, &pass.state, &statements).is_none());
    statements.values.push(b.item.id);
    let Some(node) = indicator(source, &pass.state, &statements).and_then(|id| pass.state.node(id))
    else {
        panic!("missing second meta-property");
    };
    assert_eq!(node.span.start, 13);
    statements.values = vec![a.item.id, b.item.id, explicit.item.id];
    let direct = indicator(source, &pass.state, &statements);
    assert_eq!(direct.map(|id| id.0), Some(explicit.item.id.0));
}

#[test]
fn doc_parameters_mask_names_and_doc_types_hide_await_but_pass_meta() {
    let src = b"awaitmeta";
    let span = Span {
        start: 0,
        stop: src.len(),
    };
    let mut state = Parser::empty(Mode::Ts);
    let word = push(&mut state, K::Identifier, Span { start: 0, stop: 5 }, false);
    let key = push(&mut state, K::Identifier, Span { start: 5, stop: 9 }, false);
    let found = meta(&mut state, key.id, span);
    let optional = push(&mut state, K::JsDocOptionalType(found.id), span, false);
    let variadic = push(&mut state, K::JsDocVariadicType(word.id), span, false);
    let first = push(
        &mut state,
        K::JsDocParameter(Some(word.id), optional.id),
        span,
        false,
    );
    let second = push(
        &mut state,
        K::JsDocParameter(None, variadic.id),
        span,
        false,
    );
    let result = select(src, &state, &[element(first), element(second)]);
    assert_eq!(result.indicator.map(|id| id.0), Some(found.id.0));
    assert_eq!(result.candidates, [false, false]);
    assert!(!result.possible);
}

#[test]
fn decoded_words_are_exact() {
    for (bytes, word) in [
        (br"th\u0069s".as_slice(), Word::This),
        (br"n\u{65}w".as_slice(), Word::New),
        (br"con\u0073tructor".as_slice(), Word::Constructor),
    ] {
        assert!(spells(
            bytes,
            Span {
                start: 0,
                stop: bytes.len()
            },
            word
        ));
        assert!(!spells(
            bytes,
            Span {
                start: 0,
                stop: bytes.len() - 1
            },
            word
        ));
    }
}

#[test]
fn module_rows_preserve_both_flows_and_only_box_meta_references() {
    let mut row = super::ordinary(true, super::empty());
    row.tree.ts.dynamic = true;
    row.tail.tsx.import_meta = true;
    row.tail.possible = true;
    row.passes = false;
    for (tree, tail) in [
        (None, None),
        (Some(0), None),
        (None, Some(1)),
        (Some(2), Some(3)),
    ] {
        row.tree.meta = tree.map(NodeId);
        row.tail.meta = tail.map(NodeId);
        let stored = super::pack(row);
        assert_eq!(
            matches!(stored, super::Stored::Inline(_)),
            tree.is_none() && tail.is_none()
        );
        let restored = super::unpack(&stored);
        assert_eq!(restored.tree.meta.map(|id| id.0), tree);
        assert_eq!(restored.tail.meta.map(|id| id.0), tail);
        assert!(restored.tree.ts.dynamic && !restored.tree.tsx.dynamic);
        assert!(restored.tail.tsx.import_meta && !restored.tail.ts.import_meta);
        assert!(!restored.tree.possible && restored.tail.possible);
        assert!(restored.active && !restored.passes && restored.accepts && !restored.explicit);
    }
}
