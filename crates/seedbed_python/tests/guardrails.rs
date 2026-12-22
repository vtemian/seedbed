#[cfg(test)]
mod tests {
    use seedbed_python::{
        Node, NodeId, NodeKind, ParseError, Token, TokenKind, Tree, check, parse, parse_checked,
        tokenize,
    };

    #[test]
    fn token_and_arena_layouts_stay_compact() {
        assert!(size_of::<Token>() <= 24);
        assert!(size_of::<NodeId>() <= 4);
        assert!(size_of::<NodeKind>() <= 80);
        assert!(size_of::<Node>() <= 96);
        assert!(size_of::<Tree>() <= 128);
    }

    fn reserved<T>(values: &Vec<T>) -> usize {
        values.capacity() * size_of::<T>()
    }

    #[test]
    fn repeated_keyword_calls_stay_within_the_buffer_budget() {
        let input = "x = send(timeout=3)\n".repeat(128);
        let source = input.as_bytes();
        let tokens = tokenize(source).ok().unwrap();
        let tree = parse_checked(source, &tokens).ok().unwrap();
        let bytes = reserved(&tokens)
            + reserved(&tree.nodes)
            + reserved(&tree.lists)
            + reserved(&tree.identifiers)
            + reserved(&tree.optional_lists)
            + reserved(&tree.cmp_operators);
        assert_eq!(tokens.len(), 1153);
        assert!(tree.nodes.len() <= 1281);
        assert!(bytes <= 157_280, "reserved {bytes} bytes");
    }

    fn token_ranges(text: &str, tokens: &[Token]) {
        let mut previous = 0;
        for (i, token) in tokens.iter().enumerate() {
            let range = token.range;
            assert!(previous <= range.start, "{text:?}");
            assert!(text.get(range.start..range.end).is_some(), "{text:?}");
            assert_eq!(token.kind == TokenKind::EndOfFile, i + 1 == tokens.len());
            previous = range.end;
        }
        let eof = tokens.last().unwrap().range;
        assert_eq!((eof.start, eof.end), (text.len(), text.len()));
    }

    fn failure(error: ParseError) -> (&'static str, Option<usize>) {
        match error {
            ParseError::InvalidSyntax { offset } => ("syntax", Some(offset)),
            ParseError::TooDeep { offset } => ("depth", Some(offset)),
            ParseError::TooLarge => ("size", None),
        }
    }

    fn probe(source: &[u8]) {
        let Ok(tokens) = tokenize(source) else {
            return;
        };
        let text = str::from_utf8(source).unwrap();
        token_ranges(text, &tokens);
        let separate = parse(source, &tokens).and_then(|tree| check(source, &tokens, &tree));
        let checked = parse_checked(source, &tokens);
        match &checked {
            Ok(tree) => {
                let root = usize::try_from(tree.root.0).unwrap();
                assert!(matches!(tree.nodes[root].kind, NodeKind::Mod(_)));
                for node in &tree.nodes {
                    let range = node.range;
                    assert!(text.get(range.start..range.end).is_some(), "{text:?}");
                }
            }
            Err(error) => {
                if let Some(offset) = failure(*error).1 {
                    assert!(text.is_char_boundary(offset), "{text:?} at {offset}");
                }
            }
        }
        assert_eq!(
            checked.map(|_| ()).map_err(failure),
            separate.map_err(failure),
            "{text:?}"
        );
    }

    fn mutate(seed: &str) {
        let source = seed.as_bytes();
        let tokens = tokenize(source).ok().unwrap();
        assert!(parse_checked(source, &tokens).is_ok(), "{seed:?}");
        let mut input = source.to_vec();
        for (i, original) in source.iter().enumerate() {
            probe(&source[..i]);
            for byte in u8::MIN..=u8::MAX {
                input[i] = byte;
                probe(&input);
            }
            input[i] = *original;
        }
    }

    #[test]
    fn mutations_preserve_source_ranges_and_checked_parse_results() {
        for seed in [
            "\u{feff}π = '🍐'\r\n",
            "x = f'{value:{width}}'\n",
            "match x:\n    case 1 + 2j: pass\n",
            "send(timeout=3)\n",
            "if x:\n    return [y for y in z]\n",
            "s = 'a' 'b'\n",
        ] {
            mutate(seed);
        }
    }
}
