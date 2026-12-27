"""Specialize the packed lexer for common tokens outside interpolated strings."""

import re
from string import ascii_letters, digits

from packed.access import edit


def pack_scanner(src):
    lexer = src / "lexer.rt"
    text = lexer.read_text()
    limit = re.findall(r"^const MAX_BRACKETS: usize = (\d+);$", text, re.M)
    if len(limit) != 1 or "if state.depth >= MAX_BRACKETS {" not in text:
        raise ValueError("review packed bracket stack after changing the nesting limit")
    # Derive both array lengths from the limit checked by open.
    edit(lexer,
         ("brackets: Vec<u8>,", f"brackets: [u8; {limit[0]}],"),
         ("brackets: Vec::new(),", f"brackets: [0; {limit[0]}],"),
         ("""    if state.depth < state.brackets.len() {
        state.brackets[state.depth] = closing;
    } else {
        state.brackets.push(closing);
    }""", "    state.brackets[state.depth] = closing;"))

    more = [int(chr(i) in ascii_letters + digits + "_") for i in range(256)]
    separators = [int(i < 128 and i != ord(".") and not more[i]) for i in range(256)]
    tables = (f"const ASCII_CONTINUE: [u8; 256] = {more};\n"
              f"const AFTER_DIGIT: [u8; 256] = {separators};\n")
    comma = "            b',' => (TokenKind::Comma, start + 1),"
    edit(lexer,
         ("const MAX_BRACKETS:", tables + "const MAX_BRACKETS:"),
         ("                let end = scan_name(source, start + 1);", """                let mut end = start + 1;
                while end < source.len() && ASCII_CONTINUE[usize::from(source[end])] != 0 {
                    end += 1;
                }
                if end < source.len() && source[end] >= 128 {
                    end = scan_name(source, end);
                }"""),
         (comma, """            b'0'..=b'9' if AFTER_DIGIT[usize::from(byte_at(source, start + 1))] != 0 =>
                (TokenKind::Number, start + 1),
""" + comma),
         ("    fn batch_boundaries() {", r"""    fn packed_ascii_boundaries() {
        for i in 0..256usize {
            let byte = i as u8;
            let name = super::ascii::is_name_continue(byte);
            assert_eq!(super::ASCII_CONTINUE[i] != 0, name);
            assert_eq!(super::AFTER_DIGIT[i] != 0, byte < 128 && byte != b'.' && !name);
        }
        for source in [
            "0", "7+3", "0x", "0b1", "1e+", "1_", "1.", "1j", "1if", "1α", "1\0",
            "aβ_c", "á", "a😀", "r'hi'", "7_000", "x = (1 + 2)\r\n",
        ] {
            let _ = both(source.as_bytes());
        }
    }

    #[test]
    fn batch_boundaries() {"""))
    edit(src / "lexer/number.rt",
         ("keyword_follows(source, end) || !is_name_continue(byte_at(source, end))",
          "!is_name_continue(byte_at(source, end)) || keyword_follows(source, end)"))
