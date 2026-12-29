import codecs
import hashlib
import unittest
from collections import defaultdict

import gen_unicode_names
import unicode_names


class UnicodeNames(unittest.TestCase):
    def test_pinned_oracle(self):
        digest = hashlib.sha256(unicode_names.ALIASES.read_bytes()).hexdigest()
        self.assertEqual(digest, "9953f0fcebf5ea8091c5c581e4df0e43f20d2533c84ccca7987a9bb819a896a8")
        names = unicode_names.names()
        self.assertEqual(len(names), 155475)
        for name, point in names.items():
            escape = b"\\N{" + name.lower().encode("ascii") + b"}"
            self.assertEqual(codecs.decode(escape, "unicode_escape"), chr(point))

    def test_accepts_exactly_the_character_names(self):
        names = {name.encode("ascii") for name in unicode_names.names()}
        table = unicode_names.build(list(names))
        pages = gen_unicode_names.pages(table.edges)
        self.assertEqual(len(pages), 128)
        for i in range(81920):
            word = pages[i // 640][i // 5 % 128]
            edge = (word >> (i % 5 * 25)) % 33554432
            self.assertEqual(edge, table.edges[i] if i < len(table.edges) else 0)
        children = defaultdict(list)
        for index, edge in enumerate(table.edges):
            if edge:
                target, byte = divmod(edge, 256)
                self.assertGreater(target, 0)
                children[index - byte].append((byte, target))

        def visit(state, prefix):
            if state < table.first_nonfinal:
                names.remove(prefix)
            for byte, target in children[state]:
                visit(target, prefix + bytes([byte]))

        visit(table.root, b"")
        self.assertEqual(len(names), 0)

    def test_terminal_prefix_and_shared_suffix(self):
        words = [b"A", b"AA", b"AB", b"BA", b"BB"]
        table = unicode_names.build(words)

        def accepts(word):
            state = table.root
            for byte in word:
                if state + byte >= len(table.edges):
                    return False
                state, tag = divmod(table.edges[state + byte], 256)
                if tag != byte or state == 0:
                    return False
            return state < table.first_nonfinal

        for word in words:
            self.assertTrue(accepts(word))
        for word in (b"", b"B", b"C", b"AC", b"\0", b"BB\xff", b"BAA"):
            self.assertFalse(accepts(word))
