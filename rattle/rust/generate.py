"""Generate Rust 2024 token kinds and longest-match punctuation."""

import argparse
from pathlib import Path

TARGET = Path(__file__).parent / "src/kind.rt"
CATEGORIES = """
UNKNOWN END_OF_FILE SPACE LINE_COMMENT BLOCK_COMMENT SHEBANG BOM
OUTER_DOC INNER_DOC IDENT RAW_IDENT LIFETIME RAW_LIFETIME UNDERSCORE
INTEGER FLOAT CHAR BYTE STRING BYTE_STRING C_STRING RAW_STRING RAW_BYTE_STRING RAW_C_STRING
""".split()
KEYWORDS = """
as async await break const continue crate dyn else enum extern false fn for if
impl in let loop match mod move mut pub ref return self Self static struct super
trait true type unsafe use where while
abstract become box do final gen macro override priv try typeof unsized virtual yield
""".split()
SYMBOLS = dict(zip(
    """( ) [ ] { } , ; : :: . .. ... ..= @ # $ ? ~ _ = == => ! !=
    < <= << <<= > >= >> >>= + += - -= -> * *= / /= % %= ^ ^= & &= && | |= ||""".split(),
    """LPAREN RPAREN LBRACKET RBRACKET LBRACE RBRACE COMMA SEMI COLON PATH
    DOT RANGE ELLIPSIS INCLUSIVE AT HASH DOLLAR QUESTION TILDE UNDERSCORE EQ EQEQ FAT_ARROW
    NOT NE LT LE SHL SHL_EQ GT GE SHR SHR_EQ PLUS PLUS_EQ MINUS MINUS_EQ ARROW STAR
    STAR_EQ SLASH SLASH_EQ PERCENT PERCENT_EQ CARET CARET_EQ AMP AMP_EQ AND BAR BAR_EQ OR""".split(),
    strict=True,
))


def keyword(word):
    return "SELF_TYPE_KW" if word == "Self" else word.upper() + "_KW"


def render():
    kinds = CATEGORIES + [keyword(w) for w in KEYWORDS]
    kinds += [kind for kind in SYMBOLS.values() if kind != "UNDERSCORE"]
    assert len(set(kinds)) == len(kinds)
    lines = ['#![dialect(Rust)]', '', 'use crate::ascii::byte_at;', '']
    lines += [f"pub const {kind}: usize = {i};" for i, kind in enumerate(kinds)]
    lines += [
        "", "#[total]", "pub fn keyword(word: &[u8]) -> usize",
        "    ensures {",
        f"        (result ≡ {kinds.index('IDENT')}) ⊎ (result ≡ {kinds.index('UNDERSCORE')}) ⊎",
        f"        ({len(CATEGORIES)} ≤ result × result ≤ {kinds.index(keyword(KEYWORDS[-1]))})",
        "    }",
        "{", "    match word {", '        b"_" => UNDERSCORE,',
    ]
    lines += [f'        b"{word}" => {keyword(word)},' for word in KEYWORDS]
    lines += [
        "        _ => IDENT,", "    }", "}", "", "#[total]",
        "pub fn punctuation(s: &[u8], i: usize) -> (usize, usize)",
        "    requires { i < length s.now }",
        "    ensures { ¬ (result.0 ≡ 1) × 0 < result.1 × result.1 ≤ 3 × i + result.1 ≤ length s.now }",
        "{", "    match s[i] {",
    ]
    for op in sorted(SYMBOLS, key=lambda x: (x[0], -len(x))):
        tests = [f"byte_at(s, i + {i}) == b'{c}'" for i, c in enumerate(op[1:], 1)]
        guard = " if " + " && ".join(tests) if tests else ""
        lines.append(f"        b'{op[0]}'{guard} => ({SYMBOLS[op]}, {len(op)}),")
    lines += ["        _ => (UNKNOWN, 1),", "    }", "}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if TARGET.read_text() != render():
            raise SystemExit("stale token table, run python3 generate.py")
    else:
        TARGET.write_text(render())
