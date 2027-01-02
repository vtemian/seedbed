"""Check projected module declarations against rustc, both Rattle drivers and AnTT."""

import argparse
from pathlib import Path

from conditions import KINDS, check_witnesses
from oracle import compare, reference, require

WORDS = {
    "INNER_DOC": "inner", "OUTER_DOC": "outer", "PUB_KW": "visible",
    "UNSAFE_KW": "unsafeKey", "MOD_KW": "modKey", "IDENT": "name",
    "RAW_IDENT": "name", "SEMI": "semi", "UNDERSCORE": "other", "MATCH_KW": "other",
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
    ):
        yield source, False


def project(tokens):
    term = "end"
    tails = []
    for kind, _, _ in reversed(tokens[:-1]):
        if 2 <= kind <= 6:
            continue
        word = KINDS[kind]
        if word == "RBRACE":
            tails.append(term)
            term = "end"
        elif word == "LBRACE":
            require(tails, "unclosed module body")
            term = f"(braces {term} {tails.pop()})"
        else:
            term = f"({WORDS[word]} {term})"
    require(not tails, "unexpected closing brace")
    return term


def witnesses(tokens, tree, path):
    yield "pub mod Modules"
    yield "from specs.Modules use inner, outer, visible, unsafeKey, modKey, name, semi, other"
    yield "from specs.Modules use end, braces, initial, Parse, exact"
    yield "from std.Bool use false≢true"
    yield "from std.Path use refl"
    seen = set()
    for i, (source, expected) in enumerate(examples()):
        require(source not in seen, ("duplicate", source))
        seen.add(source)
        print(f"case{i} {source!r}", flush=True)
        answer = reference(source, expected)
        term = project(compare(path, (tokens, tree), source, answer))
        if answer is not None:
            yield f"pub case{i} : Parse initial {term}"
            yield f"case{i} = (exact {term}).0 refl"
        else:
            yield f"pub case{i} : ¬ (Parse initial {term})"
            yield f"case{i} = λ d. false≢true ((exact {term}).1 d)"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tokens")
    parser.add_argument("tree")
    parser.add_argument("std", type=Path)
    args = parser.parse_args()
    check_witnesses(args.std, "Modules", "exact", witnesses, args.tokens, args.tree)
