"""Recognize streams that must pass check_tokens as the batch lexer reads them."""

import re

from packed.access import edit


def screen_tokens(src):
    # A true flag requests the ordinary checks, in their original error order.
    # Only the lexer may establish that a stream cannot fail any of them.
    check = src / "check.rt"
    text = check.read_text()
    escape = text.split("fn escape_step(", 1)[1].split("\n}", 1)[0]
    if re.findall(r"letter == b'(.)'", escape) != ["x", "u", "U", "N"]:
        raise ValueError("review packed escape detection")
    stream = text.split("fn check_stream(", 1)[1].split("\n}", 1)[0]
    if re.findall(r"(\w+)\([^\n]*\)\?;", stream) != [
        "mixed_step", "conversion_step", "escape_token", "int_digits_step",
    ]:
        raise ValueError("review packed token checks")
    edit(check, ("const MAX_INT_DIGITS:", "pub(crate) const MAX_INT_DIGITS:"),
         ("fn no_alias_span(", "pub(crate) fn no_alias_span("),
         ("fn retry_fields(", "pub(crate) fn retry_fields("))

    # batch_step checks long decimal runs. Check all remaining numbers here.
    lexer = src / "lexer.rt"
    if lexer.read_text().count("TokenKind::Number") != 3:
        raise ValueError("review packed number producers")
    edit(lexer,
         ("struct Lexer {", "struct Lexer {\n    needs_checks: bool,"),
         ("    let mut state = Lexer {", "    let mut state = Lexer {\n        needs_checks: false,"),
         ("    finish(source, state)\n", """    let needs_checks = state.needs_checks;
    let (tokens, count) = finish(source, state)?;
    Ok((tokens, count, needs_checks))
"""),
         ("    let end = lex_number(source, start)?;", """    let end = lex_number(source, start)?;
            if end - start > crate::check::MAX_INT_DIGITS {
                state.needs_checks = true;
            }"""),
         ("lex_string(source, state.pos, quote_at, prefix)?",
          "lex_string(source, state.pos, quote_at, prefix, &mut state.needs_checks)?"))

    # Interpolation goes through lex_token, as do short tails and Unicode
    # starts. The eight-byte name scanner handles its own Unicode suffix.
    edit(lexer,
         ("            emit(state, keyword(source, start, end), end);",
          """            if !crate::check::no_alias_span(source, start, end) {
                state.needs_checks = true;
            }
            emit(state, keyword(source, start, end), end);""", 2),
         ("                    emit(state, kind, start + width);",
          """                    state.needs_checks = crate::check::retry_fields(
                        state.needs_checks, kind, state.context_levels,
                    );
                    emit(state, kind, start + width);"""))

    # Only unescaped backslashes can introduce an invalid escape. Let both
    # scanners consume their normal escape pairs, even inside raw literals.
    suspect = "matches!(byte_at(source, pos + 1), b'x' | b'u' | b'U' | b'N')"
    edit(src / "lexer/string.rt",
         ("    prefix: u8,", "    prefix: u8,\n    needs_checks: &mut bool,"),
         ("    let quote = source[quote_at];\n    if byte_at", """    if matches!(kind, Literal::Bytes) {
        *needs_checks = true;
    }
    let quote = source[quote_at];
    if byte_at"""),
         *((f"scan_{name}(source, quote_at, kind)", f"scan_{name}(source, quote_at, kind, needs_checks)")
           for name in ("single", "triple")),
         ("quote_at: usize, kind: Literal)", "quote_at: usize, kind: Literal, needs_checks: &mut bool)", 2),
         ("        pos = skip_character(source, pos, quote_at, kind)?;",
          "        pos = skip_character(source, pos, quote_at, kind, needs_checks)?;", 2),
         ("            return Err(unterminated(quote_at));\n        }\n        pos = skip_character",
          r"""            return Err(unterminated(quote_at));
        }
        if byte < 128 && byte != b'\\' {
            pos += 1;
            continue;
        }
        pos = skip_character"""),
         ("    kind: Literal,", "    kind: Literal,\n    needs_checks: &mut bool,"),
         ("    let next = pos + 1;", f"""    if {suspect} {{
        *needs_checks = true;
    }}
    let next = pos + 1;"""),
         ("        for n in 0..=33 {", "        let mut needs_checks = false;\n        for n in 0..=33 {"),
         *((f"scan_triple(src.as_bytes(), 0, Literal::{kind})",
            f"scan_triple(src.as_bytes(), 0, Literal::{kind}, &mut needs_checks)", n)
           for kind, n in (("Bytes", 1), ("Text", 2))))

    # A single ASCII conversion letter immediately before ':' or '}' must
    # form one adjacent Name. Other spellings need the full conversion check.
    edit(src / "lexer/interpolated_string.rt",
         ("scan_text(source, pos, context)?", "scan_text(source, pos, context, &mut state.needs_checks)?"),
         ("fn scan_text(source: &[u8], start: usize, context: Context)",
          "fn scan_text(source: &[u8], start: usize, context: Context, needs_checks: &mut bool)"),
         ("skip_text_character(source, pos, context, named)?",
          "skip_text_character(source, pos, context, named, needs_checks)?"),
         ("    named: bool,\n) -> Result<(usize, bool), LexError>\n{\n    let byte = source[pos];",
          """    named: bool,
    needs_checks: &mut bool,
) -> Result<(usize, bool), LexError>
{
    let byte = source[pos];"""),
         ("        return skip_escape(source, pos, context, named);", f"""        if {suspect} {{
            *needs_checks = true;
        }}
        return skip_escape(source, pos, context, named);"""),
         ("        emit(state, TokenKind::Exclamation, start + 1);", """        if !matches!(byte_at(source, start + 1), b'a' | b'r' | b's')
            || !matches!(byte_at(source, start + 2), b'}' | b':')
        {
            state.needs_checks = true;
        }
        emit(state, TokenKind::Exclamation, start + 1);"""))
