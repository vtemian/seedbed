use super::key::{Key, contains};
use crate::full::FileKind;
use crate::full::checked::{Error, JSX_EMPTY_ATTRIBUTE, JSX_REPEATED_NAME, read};
use crate::text::Span;

fn rejection(src: &str, rank: usize, token: &str) {
    let Err(Error::Violation(hit)) = read(src.as_bytes(), FileKind::Tsx, 256, 64) else {
        panic!("expected checked failure for {src}");
    };
    let start = src.rfind(token).unwrap();
    assert_eq!(hit.priority, rank);
    assert_eq!(
        (hit.span.start, hit.span.stop),
        (start, start + token.len())
    );
}

#[test]
fn first_bad_attribute_wins_and_repetition_precedes_its_own_initializer() {
    rejection("<A p p={}/>;", JSX_REPEATED_NAME, "p");
    rejection("<A p={} p/>;", JSX_EMPTY_ATTRIBUTE, "{}");
    rejection("<A p p q={}/>;", JSX_REPEATED_NAME, "p");
    rejection("<A a={<B p p/>} y={}/>;", JSX_REPEATED_NAME, "p");
    rejection("<A a={<B p={}/>} y y/>;", JSX_EMPTY_ATTRIBUTE, "{}");
}

#[test]
fn namespaced_keys_keep_the_later_span_and_skip_spreads() {
    rejection(
        "<A ns:key {...x} ns : key/>;",
        JSX_REPEATED_NAME,
        "ns : key",
    );
    rejection("<A π:δ {...x} π : δ/>;", JSX_REPEATED_NAME, "π : δ");
    rejection("<A p={/*🍐*/}/>;", JSX_EMPTY_ATTRIBUTE, "{/*🍐*/}");
    rejection("// @ts-ignore\n<A k k/>;", JSX_REPEATED_NAME, "k");
    for src in [
        "<A ns:key {...x} other:key/>;",
        "<A ns:key ns:Key key/>;",
        "<A p><B p/></A>;",
        "<A p={x}>{}</A>;",
        "<A p=\"\"/>;",
    ] {
        assert!(
            read(src.as_bytes(), FileKind::Tsx, 256, 64).is_ok(),
            "{src}"
        );
    }
}

#[test]
fn key_equality_matches_a_colon_join_even_for_noncanonical_arena_spans() {
    let src = b"a:b";
    let parts = Key {
        first: Span { start: 0, stop: 1 },
        second: Some(Span { start: 2, stop: 3 }),
    };
    let written = Key {
        first: Span { start: 0, stop: 3 },
        second: None,
    };
    assert!(contains(src, &[parts], written));
    assert!(contains(src, &[written], parts));
    let long = Key {
        first: Span {
            start: 0,
            stop: usize::MAX,
        },
        second: None,
    };
    assert!(contains(src, &[long], written));
    let reverse = Key {
        first: Span { start: 3, stop: 0 },
        second: None,
    };
    assert!(!contains(src, &[reverse], parts));
}
