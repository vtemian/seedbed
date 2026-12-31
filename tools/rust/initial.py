import os
import subprocess
import unittest
from pathlib import Path

from oracle import Diagnostic, Token, diagnostic, empty_function, tokens
from reference import ROOT

DRIVER = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/rust_initial"
TRIVIA = {"bom", "shebang", "whitespace", "line", "block"}
WORDS = [("word", "fn"), ("word", "main"), ("open_paren", "("), ("close_paren", ")"),
         ("open_brace", "{"), ("close_brace", "}")]


def read(data: bytes, limit: int | None = None) -> list[Token]:
    args = [DRIVER] if limit is None else [DRIVER, str(limit)]
    result = subprocess.run(args, input=data, check=True, capture_output=True, timeout=10)
    rows = result.stdout.decode().splitlines()
    return [(kind, int(a), int(b)) for kind, a, b in (row.split() for row in rows)]


def parse(source: str) -> list[Token]:
    return read(source.encode())


def ranges(parts: list[tuple[str, str]]) -> list[Token]:
    start = 0
    result = []
    for kind, text in parts:
        end = start + len(text.encode())
        result.append((kind, start, end))
        start = end
    return result + [("eof", start, start)]


def files():
    gaps = [[("whitespace", ch)] for ch in "\t\n\v\f\r \x85\u200e\u200f\u2028\u2029"]
    gaps += [
        [("whitespace", "\r\r\n")], [("block", "/**/")], [("block", "/***/")],
        [("block", "/*λ/*π*/x*/")], [("line", "////"), ("whitespace", "\n")],
        [("line", "//😀"), ("whitespace", "\r\n")],
    ]
    for i in range(len(WORDS) + 1):
        for gap in gaps:
            parts = []
            for j, word in enumerate(WORDS):
                if j == i:
                    parts.extend(gap)
                elif j == 1:
                    parts.append(("whitespace", " "))
                parts.append(word)
            if i == len(WORDS):
                parts.extend(gap)
            yield parts
    yield [("bom", "\ufeff"), ("shebang", "#!λ\r\n"), ("block", "/*π*/"),
           WORDS[0], ("line", "//x"), ("whitespace", "\n"), *WORDS[1:], ("line", "//z")]


class InitialTests(unittest.TestCase):
    def accepted(self, parts):
        source = "".join(text for _, text in parts)
        size = len(source.encode())
        self.assertIsNone(diagnostic(source))
        visible = tokens(source, shebang=any(k == "shebang" for k, _ in parts))
        ast = empty_function(source)
        rows = parse(source)
        self.assertEqual(rows[:-7], ranges(parts))
        self.assertEqual([r for r in rows[:-8] if r[0] not in TRIVIA], visible)
        kw, name, lp, rp, lb, rb = visible
        self.assertEqual(ast.name, "main")
        self.assertEqual(ast.signature, (kw[1], rp[2]))
        self.assertEqual(ast.body, (lb[1], rb[2]))
        self.assertEqual(rows[-7:], [
            ("file", 0, size), ("item", *ast.item), ("keyword", kw[1], kw[2]),
            ("name", name[1], name[2]), ("parameters", lp[1], rp[2]),
            ("body", *ast.body), ("end", size, size),
        ])

    def test_trivia_at_each_boundary(self):
        for parts in files():
            with self.subTest(parts=parts):
                self.accepted(parts)

    def test_errors(self):
        for src, error, span, message, code, primary in [
            ("main() {}", "expected_keyword_fn", (0, 4), "missing `fn` for function definition", None, ((0, 4),)),
            ("fn () {}", "expected_name_main", (3, 4), "expected identifier, found `(`", None, ((3, 4),)),
            ("fn main{}", "expected_open_paren", (7, 8),
             "missing parameters for function definition", None, ((7, 7),)),
            ("fn main(]{}", "expected_close_paren", (8, 9),
             "mismatched closing delimiter: `]`", None, ((8, 9), (7, 8))),
            ("fn main(x){}", "expected_close_paren", (8, 9),
             "expected one of `:`, `@`, or `|`, found `)`", None, ((9, 10),)),
            ("fn main()[]", "expected_open_brace", (9, 10),
             "expected one of `->`, `where`, or `{`, found `[`", None, ((9, 10),)),
            ("fn main(){\r\n", "expected_close_brace", (12, 12),
             "this file contains an unclosed delimiter", None, ((12, 12),)),
            ("fn main() {}]", "expected_eof", (12, 13), "unexpected closing delimiter: `]`", None, ((12, 13),)),
            ("fn main() {}/*", "unterminated", (12, 14), "unterminated block comment", "E0758", ((12, 14),)),
            ("/**unfinished", "unterminated_outer", (0, 13), "unterminated block doc-comment", "E0758", ((0, 13),)),
            ("fn main(){} /*!a\r*/", "bare_cr", (16, 17),
             "bare CR not allowed in block doc-comment", None, ((16, 17),)),
            ("\ufeff///λ\r\r\nfn main() {}", "bare_cr", (8, 9),
             "bare CR not allowed in doc-comment", None, ((8, 9),)),
            ("///x\r", "bare_cr", (4, 5), "bare CR not allowed in doc-comment", None, ((4, 5),)),
        ]:
            with self.subTest(src=src):
                self.assertEqual(diagnostic(src), Diagnostic(message, code, primary))
                rows = parse(src)
                self.assertEqual(rows[-1], (error, *span))
                if error.startswith("expected_"):
                    self.assertEqual(rows[-2], ("eof", len(src.encode()), len(src.encode())))
                else:
                    self.assertEqual(len(rows), 1)

    def test_valid_rust_outside_the_initial_grammar(self):
        for src, error, start, end in [
            ("", "keyword_fn", 0, 0), ("fn f(){}", "name_main", 3, 4),
            ("fn main(){{}}", "close_brace", 10, 11),
            ("fn main(){} fn f(){}", "eof", 12, 14),
            ("///x\nfn main(){}", "keyword_fn", 0, 4),
            ("//!x\nfn main(){}", "keyword_fn", 0, 4),
            ("/**x*/fn main(){}", "keyword_fn", 0, 6),
            ("/*!x*/fn main(){}", "keyword_fn", 0, 6),
        ]:
            with self.subTest(src=src):
                self.assertIsNone(diagnostic(src))
                rows = parse(src)
                size = len(src.encode())
                self.assertEqual(rows[-2:], [("eof", size, size), ("expected_" + error, start, end)])
                self.assertEqual([r for r in rows[:-2] if r[0] not in TRIVIA], tokens(src))
        self.assertIsNone(diagnostic("fn λ(){}"))
        self.assertEqual(parse("fn λ(){}"), [("unsupported", 3, 5)])


if __name__ == "__main__":
    unittest.main()
