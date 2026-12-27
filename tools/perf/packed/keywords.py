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
         ("(keyword(source, start, end), end)", """{
                    let width = end - start;
                    if width < 2 || width > 8 {
                        (TokenKind::Name, end)
                    } else if source.len() - start >= 8 {
                        // The hash only selects a candidate. Compare all name bytes,
                        // ignoring the lookahead beyond end. Names cannot contain NUL.
                        let h = ((usize::from(byte) + usize::from(source[end - 1])) ^ (width << 4)) & 127;
                        let word = WORD[h];
                        let observed = @LOAD@;
                        let masked = observed & (u64::MAX >> ((8 - width) * 8));
                        if masked == word { (KW[h], end) } else { (TokenKind::Name, end) }
                    } else {
                        (keyword(source, start, end), end)
                    }
                }""".replace("@LOAD@", load)),
         ("    fn batch_boundaries() {", """    fn packed_keyword_candidates_need_the_whole_spelling() {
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
