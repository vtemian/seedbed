#[cfg(test)]
mod tests {
    use seedbed_typescript::full::FileKind;
    use seedbed_typescript::full::checked::{Error, read};
    use std::fmt::Write;
    use std::time::{Duration, Instant};

    const NESTED: usize = 100_000;

    fn outcome(source: &str) -> Option<(usize, usize, usize)> {
        match read(source.as_bytes(), FileKind::Ts, 64, 64) {
            Ok(_) => None,
            Err(Error::Violation(issue)) => {
                Some((issue.priority, issue.span.start, issue.span.stop))
            }
            Err(Error::File(_) | Error::Capacity) => panic!("unexpected resource or syntax error"),
        }
    }

    #[test]
    fn nested_groups_use_no_rust_stack() {
        let open = "(".repeat(NESTED);
        let close = ")".repeat(NESTED);
        assert_eq!(outcome(&format!("/{open}a{close}/u;")), None);
        let stop = NESTED + 2;
        assert_eq!(
            outcome(&format!("/{open}a/u;")),
            Some((269, stop, stop)),
            "the first missing parenthesis"
        );
    }

    #[test]
    fn nested_sets_use_no_rust_stack() {
        let open = "[".repeat(NESTED);
        let close = "]".repeat(NESTED);
        assert_eq!(outcome(&format!("/{open}a{close}/v;")), None);
    }

    #[test]
    fn long_patterns_finish_quickly() {
        let start = Instant::now();
        let captures = "(a)".repeat(20_000);
        let references = "\\1".repeat(20_000);
        assert_eq!(outcome(&format!("/{captures}{references}/u;")), None);
        let mut names = String::new();
        for i in 0..2_000 {
            write!(names, "(?<n{i}>a)\\k<n{i}>").unwrap();
        }
        assert_eq!(outcome(&format!("/{names}/u;")), None);
        assert!(start.elapsed() < Duration::from_secs(20));
    }

    #[test]
    fn earliest_issue_wins_across_body_and_flags() {
        assert_eq!(outcome("/a{3,2}/gg;"), Some((272, 3, 6)));
        assert_eq!(outcome("/a/gg;"), Some((275, 4, 5)));
        assert_eq!(outcome("a / b / g;"), None);
    }
}
