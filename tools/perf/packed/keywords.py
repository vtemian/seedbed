"""Generate a spelling-checked lookup for names in the packed lexer loop."""

import re

from packed.access import edit


def pack_keywords(package):
    src = package / "src"
    rules = (src / "lexer/keywords.rt").read_text().split("#[cfg(test)]")[0]
    pairs = re.findall(r'b"([A-Za-z]+)"(?:\) \{\s+|, )TokenKind::(Kw\w+)', rules)
    kinds = re.findall(r"^    (Kw\w+),$", (src / "token.rt").read_text(), re.M)
    if not kinds or sorted(kinds) != sorted(kind for _, kind in pairs):
        raise ValueError("keyword rules and token kinds disagree")

    spellings = [0] * 128
    tokens = ["TokenKind::Name"] * 128
    for word, kind in pairs:
        slot = ((ord(word[0]) + ord(word[-1])) ^ (len(word) << 4)) & 127
        if spellings[slot] or not 2 <= len(word) <= 8:
            raise ValueError(f"cannot place {word} in packed keyword table")
        spellings[slot] = int.from_bytes(word.encode("ascii"), "little")
        tokens[slot] = f"TokenKind::{kind}"

    tables = (f"const WORD: [u64; 128] = {spellings};\n"
              f"const KW: [TokenKind; 128] = [{', '.join(tokens)}];\n")
    load = " |\n                            ".join(
        f"(u64::from(source[start + {i}]) << {8 * i})" for i in range(8)
    )
    words = " ".join(word for word, _ in pairs)
    edit(src / "lexer.rt",
         ("const MAX_BRACKETS:", tables + "const MAX_BRACKETS:"),
         ("                let end = scan_name(source, start + 1);", """                if source.len() - start < 8 {
                    return lex_token(source, state);
                }
                // Compare eight bytes at once. Mask the high bits before adding
                // so no sum can carry into a neighboring byte. A range [a,b)
                // sets bit 7 after adding 128-a but not after adding 128-b.
                let observed = @LOAD@;
                let low = observed & 0x7f7f7f7f7f7f7f7f;
                let up = observed & 0x5f5f5f5f5f5f5f5f;
                let alpha = (up + 0x3f3f3f3f3f3f3f3f) & !(up + 0x2525252525252525);
                let digits = (low + 0x5050505050505050) & !(low + 0x4646464646464646);
                let underscore = (low + 0x2121212121212121) & !(low + 0x2020202020202020);
                let bad = (observed | !(alpha | digits | underscore)) & 0x8080808080808080;
                let mut end = start + (bad.trailing_zeros() as usize / 8);
                if bad == 0 {
                    while end < source.len() && ASCII_CONTINUE[usize::from(source[end])] != 0 {
                        end += 1;
                    }
                }
                if end < source.len() && source[end] >= 128 {
                    state.needs_checks = true;
                    end = scan_name(source, end);
                }""".replace("@LOAD@", load)),
         ("(keyword(source, start, end), end)", """let width = end - start;
                if width < 2 || width > 8 {
                    (TokenKind::Name, end)
                } else {
                    // Ignore lookahead past the name and compare all spelling bytes.
                    let h = ((usize::from(byte) + usize::from(source[end - 1])) ^ (width << 4)) & 127;
                    let masked = observed & (u64::MAX >> ((8 - width) * 8));
                    if masked == WORD[h] { (KW[h], end) } else { (TokenKind::Name, end) }
                }"""),
         ("    fn batch_boundaries() {", """    fn packed_names_stop_at_each_byte_in_the_word() {
        for lane in 1..=8usize {
            for byte in 0..128usize {
                let mut input = [b'a'; 10];
                input[lane] = byte as u8;
                let _ = both(&input);
            }
            let mut input = [b'a'; 10];
            input[lane] = 0xce;
            input[lane + 1] = 0xb2;
            assert!(both(&input).is_ok());
        }
    }

    #[test]
    fn packed_keyword_candidates_need_the_whole_spelling() {
        // Include lookahead on the last keyword and near misses with the
        // same first byte, last byte and length as an actual keyword.
        for source in [
            "@WORDS@ trailing_name",
            "whXle aXYnc c12345ue n12345al FxxxE Fxxxe affert foo îf aβd and_ True0 __debug__",
            "if x in y", "if x in", "for", "continue", "continuex", "match case type _",
        ] {
            assert!(both(source.as_bytes()).is_ok());
        }
    }

    #[test]
    fn batch_boundaries() {""".replace("@WORDS@", words)))
