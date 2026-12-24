#[cfg(test)]
mod tests {
    use seedbed_typescript::Span;
    use seedbed_typescript::full::check_keys::{Spelling, present_equal, read, spells};

    #[test]
    fn utf16_compares_identifiers_templates_and_escaped_surrogates() {
        let src = "𐐀'\\uD801\\uDC00'`𐐀`".as_bytes();
        let ident = read(src, Span { start: 0, stop: 4 }, Spelling::Identifier);
        let literal = read(src, Span { start: 4, stop: 18 }, Spelling::Quoted);
        let template = read(
            src,
            Span {
                start: 18,
                stop: 24,
            },
            Spelling::Template,
        );
        assert!(present_equal(src, ident, literal));
        assert!(present_equal(src, template, literal));
        let scalar = read(src, Span { start: 0, stop: 4 }, Spelling::Scalar);
        assert!(!present_equal(src, scalar, ident));
    }

    #[test]
    fn private_names_skip_the_marker_and_failed_reads_do_not_match() {
        let src = br"#\u0061";
        let span = Span {
            start: 0,
            stop: src.len(),
        };
        assert!(spells(src, span, Spelling::Private, b"a"));
        assert!(spells(src, span, Spelling::Raw, src));
        let broken = read(src, Span { start: 0, stop: 5 }, Spelling::Private);
        assert!(broken.is_none());
        assert!(!present_equal(src, broken, broken));
    }
}
