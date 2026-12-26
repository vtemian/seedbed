use super::check_tuple_check;
use crate::full::check_stack::Handle;
use crate::full::check_view::{child, header};
use crate::full::checked::{
    ENUM_MEMBER_PRIVATE_NAME, Error, TUPLE_MISPLACED_REST, TUPLE_OPTIONAL_AFTER_REST,
    TUPLE_OPTIONAL_REST, TUPLE_REPEATED_REST, TUPLE_REQUIRED, TUPLE_TRAILING_OPTIONAL, read,
};
use crate::full::{FileKind, parse_source_file};

fn refusal(source: &str, priority: usize, target: &str) {
    for mode in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(source.as_bytes(), mode, 256, 64) else {
            panic!("expected checked refusal for {source}");
        };
        let start = source.find(target).unwrap();
        assert_eq!(hit.priority, priority);
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + target.len())
        );
    }
}

#[test]
fn tuple_order_retains_both_flags_across_unrelated_elements() {
    refusal("type X=[A?,...T,B]", TUPLE_REQUIRED, "B");
    refusal("type X=[...A[],B,...C[]]", TUPLE_REPEATED_REST, "...C[]");
    refusal("type X=[...(A[]),b?:B]", TUPLE_OPTIONAL_AFTER_REST, "b?:B");
}

#[test]
fn named_member_restrictions_keep_the_offending_span() {
    refusal("type X=[...π?:T[]]", TUPLE_OPTIONAL_REST, "...π?:T[]");
    refusal("type X=[x:(A|B)?]", TUPLE_TRAILING_OPTIONAL, "(A|B)?");
    refusal("type X=[x:...A[]]", TUPLE_MISPLACED_REST, "...A[]");
}

#[test]
fn nested_tuple_search_only_opens_rest_members() {
    for source in [
        "type X=[...[A[]],B?]",
        "type X=[...readonly [x:A[]],B?]",
        "type X=[...keyof A[],B?]",
        "type X<T extends A[]>=[...T,...T,B?]",
        "type X=[x?:A,...B[]]",
        "type X=[...x:A[],B]",
    ] {
        assert!(
            read(source.as_bytes(), FileKind::Ts, 256, 64).is_ok(),
            "{source}"
        );
    }
    refusal(
        "type X=[...readonly [A[],...xs:(B[])],C?]",
        TUPLE_OPTIONAL_AFTER_REST,
        "C?",
    );
    refusal(
        "type X=[...readonly [...T,...B[]],...C[]]",
        TUPLE_REPEATED_REST,
        "...C[]",
    );
}

#[test]
fn a_member_can_report_both_an_optional_rest_and_a_trailing_question() {
    let source = "type X=[...x?:T?,B]";
    let Ok(file) = parse_source_file(source.as_bytes(), FileKind::Ts, 256) else {
        panic!("expected a raw tree");
    };
    let alias = child(&file, Handle::Source, 0, 0).unwrap();
    let tuple = child(&file, alias, 3, 0).unwrap();
    let member = child(&file, tuple, 0, 0).unwrap();
    let hits = check_tuple_check(&file, member, &header(&file, member).unwrap());
    let primary = hits.optional_rest.unwrap();
    let secondary = hits.trailing.unwrap();
    assert_eq!((primary.start, primary.stop), (8, 16));
    assert_eq!((secondary.start, secondary.stop), (14, 16));
    assert!(hits.misplaced.is_none());
    assert_eq!(
        check_tuple_check(&file, tuple, &header(&file, tuple).unwrap())
            .required
            .unwrap()
            .start,
        17
    );
    refusal(source, TUPLE_OPTIONAL_REST, "...x?:T?");
}

#[test]
fn original_global_priority_breaks_ties_after_source_order() {
    refusal(
        "type X=[...A[],...x?:B[]]",
        TUPLE_OPTIONAL_AFTER_REST,
        "...x?:B[]",
    );
    refusal(
        "enum E { #x } type X=[A?,B]",
        ENUM_MEMBER_PRIVATE_NAME,
        "#x",
    );
    refusal("type X=[A?,B]; enum E { #x }", TUPLE_REQUIRED, "B");
}
