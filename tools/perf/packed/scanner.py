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
         ("""        let start = state.pos;
        let byte = source[start];
        let (kind, end) = match byte {
            b' ' => {
                state.pos = start + 1;
                continue;
            }""", r"""        let mut start = state.pos;
        if source[start] == b' ' {
            start += 1;
            while start < source.len() && source[start] == b' ' {
                start += 1;
            }
            state.pos = start;
            if start == source.len() {
                break;
            }
        }
        let byte = source[start];
        let (kind, end) = match byte {"""),
         (r"            b'\n' | b'\r' => {", r"""            b'\n' if state.significant_only && state.depth > 0 => {
                // A continued line has no indentation transition.
                state.discarded += 1;
                state.line_has_token = false;
                let mut next = start + 1;
                while next < source.len() && source[next] == b' ' {
                    next += 1;
                }
                state.pos = next;
                continue;
            }
            b'#' if state.significant_only => {
                state.discarded += 1;
                state.pos = scan_comment(source, start + 1);
                continue;
            }
            b'\n' | b'\r' => {"""),
         (comma, """            b'0'..=b'9' if AFTER_DIGIT[usize::from(byte_at(source, start + 1))] != 0 =>
                (TokenKind::Number, start + 1),
            b'1'..=b'9' => {
                let mut stop = start + 1;
                while stop < source.len() && is_digit(source[stop]) {
                    stop += 1;
                }
                if AFTER_DIGIT[usize::from(byte_at(source, stop))] == 0 {
                    return lex_token(source, state);
                }
                if stop - start > crate::check::MAX_INT_DIGITS {
                    state.needs_checks = true;
                }
                (TokenKind::Number, stop)
            }
""" + comma),
         ("    fn batch_boundaries() {", r"""    fn packed_ascii_boundaries() {
        for i in 0..256usize {
            let byte = i as u8;
            let name = super::ascii::is_name_continue(byte);
            assert_eq!(super::ASCII_CONTINUE[i] != 0, name);
            assert_eq!(super::AFTER_DIGIT[i] != 0, byte < 128 && byte != b'.' && !name);
        }
        for source in [
            "12", "1010+2", "123_4", "123e+2", "12j", "011", "123β", "123if", "123.",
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
