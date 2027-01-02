import subprocess
import unittest
from unittest.mock import patch

from oracle import Diagnostic, Function, Locations, diagnostic, empty_function, tokens, tree


class OracleTests(unittest.TestCase):
    def test_parse_only_skips_later_phases(self):
        for src in ("missing!{}", "mod missing;", "fn f(){missing}", "fn f(){let _: i32 = false;}"):
            with self.subTest(src=src):
                self.assertIsNone(diagnostic(src))
                self.assertIn("Item {", tree(src))
        self.assertIn("kind: MacCall(", tree("missing!{}"))

    def test_first_error_and_all_its_primary_ranges(self):
        cases = [
            ("\ufeff//λ\r\nfn () {}", "expected identifier, found `(`", None, ((12, 13),)),
            ("\ufeff///λ\r\r\nfn main() {}", "bare CR not allowed in doc-comment", None, ((8, 9),)),
            ("///x\r", "bare CR not allowed in doc-comment", None, ((4, 5),)),
            ("fn main(]{}", "mismatched closing delimiter: `]`", None, ((8, 9), (7, 8))),
            ("fn main(){\r\n", "this file contains an unclosed delimiter", None, ((12, 12),)),
            ("fn main() {}/*", "unterminated block comment", "E0758", ((12, 14),)),
        ]
        for source, message, code, spans in cases:
            with self.subTest(source=source):
                self.assertEqual(diagnostic(source), Diagnostic(message, code, spans))

    def test_failures_are_distinct_from_rejections(self):
        for status, data in [(101, b""), (1, b'{"level":"error","spans":[]}'), (1, b"bad json")]:
            run = subprocess.CompletedProcess(["rustc"], status, b"", data)
            with patch("oracle.subprocess.run", return_value=run), self.assertRaises(ValueError):
                diagnostic("fn main() {}")

    def test_column_mapping_keeps_original_bytes(self):
        src = "\ufeff/*λ*/\tfn\u2028main(/**/)\r\n{\n//π\n} //x"
        self.assertEqual(empty_function(src), Function("main", (10, 35), (10, 25), (27, 35)))
        self.assertEqual(tokens(src), [
            ("word", 10, 12), ("word", 15, 19), ("open_paren", 19, 20),
            ("close_paren", 24, 25), ("open_brace", 27, 28), ("close_brace", 34, 35),
        ])
        loc = Locations("λ\r\nx")
        for line, col in [(0, 1), (1, 0), (1, 3), (3, 1)]:
            with self.assertRaises(ValueError):
                loc.byte(line, col)
        with self.assertRaises(ValueError):
            loc.span(("2", "1", "1", "2"))

    def test_wrapped_stream_does_not_lex_the_shebang(self):
        src = "\ufeff#!λ\r\nfn main() {}"
        self.assertEqual(empty_function(src), Function("main", (9, 21), (9, 18), (19, 21)))
        self.assertEqual(tokens(src, shebang=True), [
            ("word", 9, 11), ("word", 12, 16), ("open_paren", 16, 17),
            ("close_paren", 17, 18), ("open_brace", 19, 20), ("close_brace", 20, 21),
        ])
        self.assertEqual(tokens("#!λ", shebang=True), [])
        with self.assertRaises(ValueError):
            tokens("fn main() {}", shebang=True)

    def test_token_kinds_docs_and_nested_delimiters(self):
        src = "//!xyz\n///😀\n/*!a*/ /**x*/ fn main () {[]}"
        self.assertEqual(tokens(src), [
            ("line_inner", 0, 6), ("line_outer", 7, 14),
            ("block_inner", 15, 21), ("block_outer", 22, 28),
            ("word", 29, 31), ("word", 32, 36),
            ("open_paren", 37, 38), ("close_paren", 38, 39),
            ("open_brace", 40, 41), ("open_bracket", 41, 42),
            ("close_bracket", 42, 43), ("close_brace", 43, 44),
        ])
        doc = '///Token { " tokens: TokenStream( }'
        self.assertEqual(tokens(doc), [("line_outer", 0, len(doc))])
        self.assertEqual(tokens("////\r\n/**/"), [])
        with self.assertRaises(ValueError):
            tokens("///x\r")

    def test_rawness_and_original_spelling(self):
        self.assertEqual(tokens("fn r#fn r#café r#cafe\u0301"), [
            ("word", 0, 2), ("raw_word", 3, 7), ("raw_word", 8, 15), ("raw_word", 16, 24),
        ])
        with self.assertRaises(ValueError):
            tokens("r#self")

    def test_lifetime_spans_and_keyword_context(self):
        self.assertEqual(tokens("<'fn 'r#fn 'r#λ>"), [
            ("lt", 0, 1), ("lifetime", 1, 4), ("raw_lifetime", 5, 10),
            ("raw_lifetime", 11, 16), ("gt", 16, 17),
        ])
        self.assertIsNone(diagnostic("t!{'fn}"))
        self.assertEqual(diagnostic("fn f<'fn>(){}"),
                         Diagnostic("lifetimes cannot use keyword names", None, ((5, 8),)))
        self.assertIsNone(diagnostic("fn f<'r#fn>(){}"))
        with self.assertRaises(ValueError):
            tokens("'r#Self")

    def test_unknown_tokens_and_unexpected_tree_shapes_fail(self):
        for src in ["x + y", "} fn a() {"]:
            with self.subTest(src=src), self.assertRaises(ValueError):
                tokens(src)
        for src in ["", "fn a(){} fn b(){}", "fn a(b:B){}", "fn a(){{}}", "fn a() {let x = ;}",
                    "pub fn a(){}", "async fn a(){}", "fn a<T>(){}", "fn a()->(){}", "///x\nfn a(){}"]:
            with self.subTest(src=src), self.assertRaises(ValueError):
                empty_function(src)
