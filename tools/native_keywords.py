import argparse
import re
import shutil
from pathlib import Path

import link_rattle as link


def slots(spec):
    entries = spec.split("keywords = ", 1)[1].split("abbrev pub text", 1)[0]
    pairs = re.findall(r'\(codes "([A-Za-z]+)", (Kw[A-Za-z]+)\)', entries)
    if not pairs or " ".join(entries.split()) != "[ " + ", ".join(
        f'(codes "{word}", {kind})' for word, kind in pairs
    ) + " ]":
        raise ValueError("unexpected keyword table")
    rows = [(0, "Name", bytes(8))] * 128
    for word, kind in pairs:
        encoded = word.encode("ascii")
        if not 2 <= len(encoded) <= 8:
            raise ValueError(f"invalid keyword length for {word}")
        index = (encoded[0] + encoded[-1] + 19 * len(encoded)) % len(rows)
        if rows[index][0]:
            raise ValueError(f"keyword slot collision at {index} for {word}")
        rows[index] = (len(encoded), kind, encoded.ljust(8, b"\0"))
    return rows


def certificate(spec):
    rows = slots(spec)
    items = ",\n    ".join(f"({n}, rt.token-TokenKind.{kind}, [ {', '.join(map(str, raw))} ])"
                           for n, kind, raw in rows)
    checks = "((refl, refl),\n    " * len(rows) + "refl" + ")" * len(rows)
    return f"""use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.KeywordSlots use Row, Valid
from RattleGenerated.Prelude use List, [], ◌∷◌
from std.Path use refl

abbrev pub rows : List Row
rows = [
    {items}
]

pub checked : Valid 0 rows
checked = {checks}
"""


BODY = """    let len = end - start;
    let key = (usize::from(source[start]) + usize::from(source[end - 1]) + 19 * len) % 128;
    let hit = &KEYWORDS[key];
    if usize::from(hit.0) != len {
        return TokenKind::Name;
    }
    let mut i = 0;
    while i < len {
        if source[start + i] != hit.2[i] {
            return TokenKind::Name;
        }
        i += 1;
    }
    hit.1
}

"""

INVARIANT = """abbrev pub lexer-keywords-keyword {𝓁} : parser_frames.lexer-keywords-keyword-given {𝓁, _}
lexer-keywords-keyword = record {
  loop-i = λ now. now.i ≤ now.len × SamePrefix now.source.now now.args.start now.hit.now.2 now.i;
  loop-i-measure = λ now. now.len - now.i;
}

"""


def runtime(spec):
    rows = (f"    ({n}, TokenKind::{kind}, [{', '.join(map(str, raw))}])," for n, kind, raw in slots(spec))
    return BODY + "const KEYWORDS: [(u8, TokenKind, [u8; 8]); 128] = [\n" + "\n".join(rows) + "\n];\n\n"


def replace_range(path, start, stop, replacement):
    text = path.read_text()
    before, _, remaining = text.partition(start)
    if text.count(start) != 1 or remaining.count(stop) != 1:
        raise ValueError(f"unexpected layout in {path}")
    path.write_text(before + replacement + stop + remaining.split(stop, 1)[1])


def answers():
    imports = """from Rattle.seedbed_python.crate.contracts use lexer-keywords-KEYWORDS-value
from Rattle.seedbed_python.specs.KeywordSlots use resolve
from Rattle.seedbed_python.specs.KeywordTable use checked as checked_slots
"""
    proofs = ""
    for suffix in ("-then-from-len", "-then-source-hit", ""):
        name = f"lexer-keywords-keyword-returns{suffix}-clause-classification"
        imports += f"from Rattle.seedbed_python.crate.needs use {name}-goal\n"
        proofs += f"""pub {name} {{𝓁}} : {name}-goal {{𝓁}}
{name} known = λ ordered within.
    let a = known.args in
    resolve (lexer-keywords-KEYWORDS-value {{𝓁}}) checked_slots a.source.now a.start a.end
        known.element-source.value known.element-source-2.value known.key.result known.element-value.value _
        known.element-value.is known.element-source.is known.element-source-2.is
        (grind only (known.key.is, known.from.ensures.value, known.from-2.ensures.value, known.len-2.is))
        (grind) within (grind default_tactic)

"""
    return imports, proofs


def install(target):
    specs = target / "specs"
    spec = (specs / "Keywords.antt").read_text()
    source = target / "src/lexer/keywords.rt"
    replace_range(source, "    match source[start] {", "#[cfg(test)]", runtime(spec))
    replace_range(target / "proofs/Invariants.antt", "abbrev pub lexer-keywords-word_is ",
                  "abbrev pub lexer-name-scan_name ", INVARIANT)
    proof = target / "proofs/Lib.antt"
    imports, proofs = answers()
    header = "from Rattle.seedbed_python.crate.needs use\n"
    proof.write_text(link.replace_once(proof.read_text(), header, imports + header))
    replace_range(proof, "    lexer-keywords-keyword-returns-clause-classification-goal,",
                  "    parser-start_parser-returns-then-not-ends_with_end_of_file-clause-completed-goal,", "")
    replace_range(proof, "pub lexer-keywords-keyword-returns-clause-classification {",
                  "pub lexer-encoding-declared_name-loop-pos-preserved {", proofs)


def install_sign(target):
    source = target / "src/parser/expression.rt"
    original = "".join(f"""    let found = unary(source, state, pos, budget, Unary::{tag})?;
    if let Some(hit) = found {{
        return Ok(Some(hit));
    }}
""" for tag in ("Plus", "Minus", "Invert"))
    selected = """    let which = if at(state, pos, TokenKind::Plus) {
        Unary::Plus
    } else if at(state, pos, TokenKind::Minus) {
        Unary::Minus
    } else if at(state, pos, TokenKind::Tilde) {
        Unary::Invert
    } else {
        return parse_power(source, state, pos, budget);
    };
    let found = unary(source, state, pos, budget, which)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
"""
    source.write_text(link.replace_once(source.read_text(), original, selected))


def prepare(target, *, select_sign=False):
    target.mkdir()
    for folder in ("src", "tests", "examples", "specs", "proofs"):
        shutil.copytree(link.RATTLE / folder, target / folder)
    shutil.copyfile(link.RATTLE / "BUILD.bazel", target / "BUILD.bazel")
    specs = target / "specs"
    shutil.copyfile(link.RATTLE / "linked/KeywordSlots.antt", specs / "KeywordSlots.antt")
    (specs / "KeywordTable.antt").write_text(certificate((specs / "Keywords.antt").read_text()))
    lib = specs / "Lib.antt"
    lib.write_text("pub mod KeywordSlots\npub mod KeywordTable\n" + lib.read_text())
    install(target)
    if select_sign:
        install_sign(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Generate the Rattle keyword table experiment in a new directory")
    parser.add_argument("target", type=Path)
    parser.add_argument("--select-sign", action="store_true", help="dispatch unary signs by their first token")
    args = parser.parse_args()
    prepare(args.target, select_sign=args.select_sign)
