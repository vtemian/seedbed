use super::check_tuple_check;
use crate::full::check_stack::Handle;
use crate::full::check_view::child;
use crate::full::checked::{
    Error, TUPLE_MISPLACED_REST, TUPLE_OPTIONAL_REST, TUPLE_TRAILING_OPTIONAL, read,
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
fn named_member_restrictions_keep_the_offending_span() {
    refusal("type X=[...π?:T[]]", TUPLE_OPTIONAL_REST, "...π?:T[]");
    refusal("type X=[x:(A|B)?]", TUPLE_TRAILING_OPTIONAL, "(A|B)?");
    refusal("type X=[x:...A[]]", TUPLE_MISPLACED_REST, "...A[]");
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
    let hits = check_tuple_check(&file, member);
    let primary = hits.optional_rest.unwrap();
    let secondary = hits.trailing.unwrap();
    assert_eq!((primary.start, primary.stop), (8, 16));
    assert_eq!((secondary.start, secondary.stop), (14, 16));
    assert!(hits.misplaced.is_none());
    refusal(source, TUPLE_OPTIONAL_REST, "...x?:T?");
}
