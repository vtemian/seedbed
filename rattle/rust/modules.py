"""Compare rustc and Rattle decisions with the flat AnTT module reader."""

import argparse
from pathlib import Path

from conditions import KINDS, check_witnesses
from oracle import compare, reference, require

MARKS = {
    "INNER_DOC": "innerDoc", "OUTER_DOC": "outerDoc", "PUB_KW": "publicWord",
    "UNSAFE_KW": "unsafeWord", "MOD_KW": "modWord", "IDENT": "ident",
    "RAW_IDENT": "ident", "SEMI": "terminator", "UNDERSCORE": "unknown", "MATCH_KW": "unknown",
    "LBRACE": "leftBrace", "RBRACE": "rightBrace",
}


def examples():
    yield "", True
    yield "//! crate\n//! more", True
    yield "mod x { //! inside\n } mod y;", True
    yield "//! crate\n/// docs\n/// more\npub mod a { mod b { mod c; } mod d; } mod e;", True
    for visibility in ("", "pub "):
        for safety in ("", "unsafe /* gap */ "):
            for body in (";", " {}", " { //! docs\n/// child\nunsafe mod Δ; }"):
                prefix = visibility + safety + "mod "
                yield prefix + "r#match" + body, True
                yield prefix + "match" + body, False
    for source in (
        "mod", "mod m", "mod _;", "mod m n;", "mod m {};", "mod m;;", ";mod m;",
        "/// doc", "/// doc\n//! inner\nmod m;", "mod a; //! late\nmod b;",
        "pub", "pub pub mod m;", "pub /// doc\nmod m;", "unsafe", "unsafe pub mod m;",
        "unsafe unsafe mod m;", "mod a { /// doc\n }", "mod a { mod b } mod c;",
        "mod a { mod b; //! late\n }", "mod a {} mod b", "mod a { mod b; } ;",
        "}", "{", "mod x {", "mod x }", "mod x; }", "mod x { mod y;",
        "mod x { mod y { }", "mod x { mod y; }}", "mod x {} } mod y {",
        "mod x { pub }", "mod x { unsafe }", "mod x { mod }",
    ):
        yield source, False


def project(tokens):
    marks = [MARKS[KINDS[k]] for k, _, _ in tokens[:-1] if not 2 <= k <= 6]
    return "(" + " ∷ ".join([*marks, "[]"]) + ")"


def witnesses(tokens, tree, path):
    yield "pub mod Modules"
    yield "from specs.Modules use innerDoc, outerDoc, publicWord, unsafeWord, modWord, ident"
    yield "from specs.Modules use terminator, leftBrace, rightBrace, unknown, Declarations, flat-exact"
    yield "from std.Bool use false≢true"
    yield "from std.List use [], ◌∷◌"
    yield "from std.Path use refl"
    seen = set()
    for i, (source, expected) in enumerate(examples()):
        require(source not in seen, ("duplicate", source))
        seen.add(source)
        print(f"case{i} {source!r}", flush=True)
        answer = reference(source, expected)
        term = project(compare(path, (tokens, tree), source, answer))
        if answer is not None:
            yield f"pub case{i} : Declarations {term}"
            yield f"case{i} = (flat-exact {term}).0 refl"
        else:
            yield f"pub case{i} : ¬ (Declarations {term})"
            yield f"case{i} = λ d. false≢true ((flat-exact {term}).1 d)"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tokens")
    parser.add_argument("tree")
    parser.add_argument("std", type=Path)
    args = parser.parse_args()
    check_witnesses(args.std, "Modules", "flat-exact", witnesses, args.tokens, args.tree)
