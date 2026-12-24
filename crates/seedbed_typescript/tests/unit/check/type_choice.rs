use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{Error, read};
use crate::text::Span;

pub(super) fn reject(text: &str, part: &str, emit: fn(Span) -> Issue) {
    let start = text.rfind(part).unwrap();
    let stop = start + part.len();
    let expected = emit(Span { start, stop });
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 64) else {
            panic!("expected rejection of {text}");
        };
        assert_eq!(hit.priority, expected.priority, "{text}");
        assert_eq!((hit.span.start, hit.span.stop), (start, stop), "{text}");
    }
}

pub(super) fn accept(text: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(read(text.as_bytes(), kind, 256, 64).is_ok(), "{text}");
    }
}
