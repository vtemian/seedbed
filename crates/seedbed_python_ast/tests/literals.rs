#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::path::Path;

    use seedbed_python::NodeId;
    use seedbed_python_ast::{Ast, Constant};

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn unescaped(text: &str) -> String {
        let mut parts = text.split('%');
        let mut bytes = parts.next().unwrap().as_bytes().to_vec();
        for part in parts {
            let (code, rest) = part.split_at(2);
            bytes.push(u8::from_str_radix(code, 16).unwrap());
            bytes.extend(rest.as_bytes());
        }
        String::from_utf8(bytes).unwrap()
    }

    fn hexadecimal(bytes: &[u8]) -> String {
        let mut text = String::new();
        for byte in bytes {
            write!(text, "{byte:02x}").unwrap();
        }
        text
    }

    fn shown(constant: &Constant<'_>) -> String {
        match constant {
            Constant::Text(text) => format!("str:{text}"),
            Constant::Bytes(bytes) => format!("bytes:{}", hexadecimal(bytes)),
            Constant::Integer(value) => format!("int:{value:x}"),
            Constant::Float(value) => format!("float:{:016x}", value.to_bits()),
            Constant::Imaginary(value) => format!("imaginary:{:016x}", value.to_bits()),
            Constant::Bool(value) => format!("bool:{value}"),
            Constant::None => "none".to_owned(),
            Constant::Ellipsis => "ellipsis".to_owned(),
        }
    }

    fn constants(ast: &Ast) -> Vec<Constant<'_>> {
        ast.nodes().filter_map(|id| ast.constant(id)).collect()
    }

    fn values(source: &str) -> Vec<String> {
        constants(&read(source)).iter().map(shown).collect()
    }

    #[test]
    fn a_constant_has_the_value_python_gives() {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/rules/literal_cases.tsv");
        let cases = fs::read_to_string(path).unwrap();
        let mut wrong = Vec::new();
        for case in cases.lines() {
            let mut columns = case.split('\t').map(unescaped);
            let source = columns.next().unwrap();
            let expected: Vec<String> = columns.collect();
            let found = values(&source);
            if found != expected {
                wrong.push(format!("{source:?}: {found:?}, not {expected:?}"));
            }
        }
        assert!(cases.lines().count() >= 300);
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    #[test]
    fn equal_integers_are_equal_in_any_base() {
        let ast = read("[0x1_0000_0000_0000_0000, 18446744073709551616, 0o2000000000000000000000]");
        let found = constants(&ast);
        assert!(found[0] == found[1] && found[1] == found[2]);
        let ast = read("[16, 0x10, 0x11]");
        let found = constants(&ast);
        assert!(found[0] == found[1] && found[1] != found[2]);
    }

    #[test]
    fn an_integer_that_fits_is_read_as_a_number() {
        let ast = read("[0, 4294967296, 18446744073709551615, 18446744073709551616]");
        let small: Vec<Option<u64>> = constants(&ast)
            .iter()
            .map(|constant| match constant {
                Constant::Integer(value) => value.small(),
                Constant::Text(_)
                | Constant::Bytes(_)
                | Constant::Float(_)
                | Constant::Imaginary(_)
                | Constant::Bool(_)
                | Constant::None
                | Constant::Ellipsis => None,
            })
            .collect();
        assert_eq!(small, [Some(0), Some(4_294_967_296), Some(u64::MAX), None]);
    }

    #[test]
    fn a_node_that_is_no_constant_has_no_value() {
        let ast = read("a\n");
        let found: Vec<NodeId> = ast.nodes().collect();
        assert!(found.iter().all(|id| ast.constant(*id).is_none()));
    }

    #[test]
    fn a_long_chain_of_strings_is_read() {
        let source = vec!["'a'"; 20_000].join(" + ");
        assert_eq!(constants(&read(&source)).len(), 20_000);
    }
}
