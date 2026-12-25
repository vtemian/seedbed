#[cfg(test)]
mod tests {
    use seedbed_typescript::full::checked::read;
    use seedbed_typescript::full::{FileKind, parse_source_file, sufficient_depth};

    fn nested(open: &str, middle: &str, close: &str, count: usize) -> String {
        format!("{}{middle}{}", open.repeat(count), close.repeat(count))
    }

    fn accepts(text: &str, kind: FileKind) -> bool {
        let depth = sufficient_depth(text.len()).unwrap();
        parse_source_file(text.as_bytes(), kind, depth).is_ok()
    }

    #[test]
    fn nested_expressions_parse_without_repeating_failed_alternatives() {
        let shapes = [
            ("(b=", ")"),
            ("a?(b=", "):c"),
            ("async(b=", ")"),
            ("({[", "]:1})"),
            ("(", ")"),
            ("(b=", ")=>1"),
        ];
        for (open, close) in shapes {
            for kind in [FileKind::Ts, FileKind::Tsx] {
                let text = format!("x={};", nested(open, "1", close, 24));
                assert!(accepts(&text, kind), "{open}{close}");
            }
        }
    }

    #[test]
    fn nested_types_parse_without_repeating_failed_alternatives() {
        for (open, close) in [
            ("{[k in ", "]:1}"),
            ("(a:", ")=>b"),
            ("A<", ">"),
            ("(", ")"),
        ] {
            let text = format!("let x:{};", nested(open, "B", close, 24));
            assert!(accepts(&text, FileKind::Ts), "{open}{close}");
        }
    }

    #[test]
    fn a_remembered_failure_depends_on_the_position_and_the_context() {
        let source = "x=(b=(c=1));async function f(){x=(b=(c=await y))}x=(b=(c=1))=>2;";
        assert!(accepts(source, FileKind::Ts));
        let depth = sufficient_depth(source.len()).unwrap();
        assert!(read(source.as_bytes(), FileKind::Ts, depth, 4096).is_ok());
    }

    #[test]
    fn the_sufficient_depth_reports_an_unrepresentable_length() {
        assert_eq!(sufficient_depth(0), Some(52));
        assert_eq!(sufficient_depth(usize::MAX), None);
    }
}
