"""Store token offsets in 32 bits and reject larger sources before lexing."""

import re

from packed.access import HERE, edit

GUARD = """fn check_length(len: usize) -> Result<(), LexError> {
    if len > u32::MAX as usize {
        return Err(LexError::SourceTooLarge { offset: u32::MAX as usize });
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn packed_length_limit() {
    let top = u32::MAX as usize;
    assert!(check_length(top).is_ok());
    if let Some(beyond) = top.checked_add(1) {
        assert!(matches!(check_length(beyond),
            Err(LexError::SourceTooLarge { offset }) if offset == top));
    }
}

"""


def constructors(path, expected):
    def checked(match):
        kind, span = match.groups()
        return f"Token::new({kind or 'kind'}, {span}).unwrap()"

    pattern = r"\bToken \{\s*kind(?:: (TokenKind::\w+))?,\s*range: (TextRange \{ [^{}]+ \}),?\s*\}"
    text, count = re.subn(pattern, checked, path.read_text())
    if count != expected:
        raise ValueError(f"{path}: expected {expected} token constructors, found {count}")
    path.write_text(text)


def pack_tokens(package):
    src = package / "src"
    lexer = src / "lexer.rt"
    edit(src / "token.rt", ("    pub range: TextRange,\n}\n", (HERE / "token.rt").read_text()))
    edit(src / "error.rt", ("pub enum LexError {", "pub enum LexError {\n    SourceTooLarge { offset: usize },"))
    start = "fn start_state(source: &[u8]) -> Result<Lexer, LexError>\n{\n"
    edit(lexer,
         ("    check_text(source)?;\n", ""),
         ("    let checked = check_text(source);\n    checked?;\n", ""),
         (start, GUARD + start + "    check_length(source.len())?;\n    check_text(source)?;\n"),
         ("LexError::NullByte { offset } =>",
          'LexError::SourceTooLarge { offset } => format!("SourceTooLarge {offset}\\n"),\n'
          "            LexError::NullByte { offset } =>"),
         ("a.range.", "a.range().", 2), ("b.range.", "b.range().", 2),
         ("token.range.", "token.range().", 2))
    for example in ("tree", "tokens"):
        edit(package / f"examples/{example}/main.rt",
             ("| LexError::NullByte", "| LexError::SourceTooLarge { offset }\n        | LexError::NullByte"))
    edit(package / "examples/tokens/main.rt", ("token.range.", "token.range().", 2))
    constructors(lexer, 1)
    constructors(src / "parser.rt", 10)
    constructors(src / "check.rt", 2)
    # This stress test constructs arbitrary tokens at the maximum offset.
    edit(src / "check.rt", ("const TOP: usize = usize::MAX;", "const TOP: usize = u32::MAX as usize;"))
    for path in [src / "parser.rt", src / "check.rt", *(src / "parser").glob("*.rt")]:
        text = path.read_text()
        uses = r"\b((?:state\.tokens\[[^\]]+\]|current|tok)\.range)\b(?!\()"
        changed = re.sub(uses, r"\1()", text)
        if changed != text:
            path.write_text(changed)
