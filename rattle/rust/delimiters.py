"""Compare rustc delimiter acceptance with the Rattle tree driver and AnTT on Rattle tokens."""

import argparse
from pathlib import Path

from conditions import KINDS, check_witnesses
from oracle import compiler, read_rows, require, validate_tree

SYMBOLS = {
    "LPAREN": "(opening round)", "RPAREN": "(closing round)",
    "LBRACKET": "(opening square)", "RBRACKET": "(closing square)",
    "LBRACE": "(opening brace)", "RBRACE": "(closing brace)",
}


def examples():
    yield "m!{}", True
    yield "m!{([]) {x} [a, (b)]}", True
    yield """m!{"]" /* ) */ ['}']}""", True
    yield 'm!{r#"{]"# // )\n x}', True
    pairs = ("()", "[]", "{}")
    for left, right in pairs:
        yield "m!{" + left + "x", False
        yield "m!{}" + right, False
        for other, close in pairs:
            yield "m!{" + left + "x" + close + "}", right == close
            yield "m!{" + left + other + right + close + "}", left == other


def witnesses(tokens, tree, path):
    yield "pub mod Delimiters"
    yield "from specs.Delimiters use opening, closing, round, square, brace, leaf, Forest, exact"
    yield "from std.Bool use false≢true"
    yield "from std.List use [], ◌∷◌"
    yield "from std.Path use refl"
    seen = set()
    for i, (source, expected) in enumerate(examples()):
        require(source not in seen, ("duplicate", source))
        seen.add(source)
        accepted = compiler(source, "-Zparse-crate-root-only") is not None
        require(accepted == expected, ("unexpected rustc decision", source))
        size = path.write_bytes(source.encode())
        raw, error = read_rows(tokens, path, 3)
        require(error is None and raw[-1] == [1, size, size], ("token driver", source, error))
        symbols = []
        end = 0
        for kind, a, b in raw[:-1]:
            require(kind > 1 and end == a < b <= size, ("token coverage", source, a, b))
            end = b
            if kind > 6:
                symbols.append(SYMBOLS.get(KINDS[kind], "leaf"))
        require(end == size, ("missing bytes", source))
        rows, issue = read_rows(tree, path, 4)
        require(accepted == (issue is None), ("tree decision", source, issue))
        if accepted:
            validate_tree(rows, size)
        else:
            require(issue[0] != 6, ("depth limit", source))
        print(f"case{i} {source!r}", flush=True)
        term = "(" + " ∷ ".join([*symbols, "[]"]) + ")"
        if accepted:
            yield f"pub case{i} : Forest {term} []"
            yield f"case{i} = (exact {term}).0 refl"
        else:
            yield f"pub case{i} : ¬ (Forest {term} [])"
            yield f"case{i} = λ trees. false≢true ((exact {term}).1 trees)"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tokens")
    parser.add_argument("tree")
    parser.add_argument("std", type=Path)
    args = parser.parse_args()
    check_witnesses(args.std, "Delimiters", "exact", witnesses, args.tokens, args.tree)
