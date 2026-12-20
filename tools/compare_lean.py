import argparse
import json
import struct
import sys
from pathlib import Path

import compare_proofs
import port_examples
import port_proofs

APP, VAR, CONST, SORT, LAM, PI, LET, PROJ, NAT, STR, ZERO, SUCC, MAX, IMAX, PARAM, LIST = range(16)
AXIOM, QUOT, THEOREM, OPAQUE, DEFINITION, INDUCTIVE, CONSTRUCTOR, RECURSOR = range(8)
TABLE = "seedbed_python.lexer.name.continuation_table"
RUST_BOUND = "seedbed_python.parser.action.widen._proof_1"
RATTLE_BOUND = "seedbed_python.lexer.name.CONTINUATION_CLASS._proof_1"
BOUND = ("usize bound",)
ALIASES = {
    f"seedbed_python.{old}": f"seedbed_python.{new}" for old, new in {
        "lexer.cursor.byte_at": "lexer.ascii.byte_at",
        "lexer.cursor.is_digit": "lexer.ascii.is_digit",
        "lexer.cursor.is_line_end": "lexer.ascii.is_line_end",
        "lexer.cursor.is_name_start": "lexer.ascii.is_name_start",
        "lexer.cursor.is_name_continue": "lexer.ascii.is_name_continue",
        "lexer.encoding.ascii_block": "lexer.ascii.ascii_block",
        "lexer.encoding.ascii_block_loop": "lexer.ascii.ascii_block_loop",
        "lexer.encoding.ASCII_BLOCK_WIDTH": "lexer.ascii.ASCII_BLOCK_WIDTH",
        "check.byte_at": "lexer.ascii.byte_at",
        "check.is_digit": "lexer.ascii.is_digit",
        "check.is_quote": "lexer.string.is_quote",
        "check.is_significant": "parser.is_significant",
        "check.text_is": "parser.same_text",
        "check.text_is_loop": "parser.same_text_loop",
    }.items()
}


def names(data, words, offset):
    count = words[offset]
    start = 4 * (offset + 1 + count)
    if start > len(data):
        raise ValueError("truncated name table")
    previous = 0
    result = []
    for end in words[offset + 1:offset + 1 + count]:
        if not previous <= end <= len(data) - start:
            raise ValueError("invalid name offset")
        result.append(data[start + previous:start + end].decode())
        previous = end
    return result


def declarations(words, labels):
    stream = iter(words)

    def read():
        return next(stream)

    def take(count):
        return tuple(read() for _ in range(count))

    def sequence():
        return take(read())

    modules = []
    for _ in range(read()):
        modules.append(labels[read()])
        sequence()
    while index := read():
        module = modules[read()]
        levels = tuple(labels[i] for i in sequence())
        ty, flags = take(2)
        if flags & (1 << 10):
            take(4)
        if flags & (1 << 11):
            take(2)
        if flags & (1 << 12):
            read()
        kind = read()
        if kind == THEOREM:
            read()
            yield labels[index], module, levels, ty
        elif kind == OPAQUE:
            read()
        elif kind == DEFINITION:
            take(2)
        elif kind == INDUCTIVE:
            take(2)
            sequence()
            sequence()
            read()
            if read() & 4:
                sequence()
        elif kind == CONSTRUCTOR:
            take(4)
        elif kind == RECURSOR:
            sequence()
            take(6)
            take(3 * read())
        elif kind not in (AXIOM, QUOT):
            raise ValueError(f"unknown declaration kind {kind}")


def term(words, labels, aliases, intern):
    root, size = words[:2]
    cells = {}
    i = 1
    while i < size:
        p = 2 * i
        first, b = words[p:p + 2]
        tag, a = divmod(first, 1 << 28)
        width = 1
        if tag in (APP, MAX, IMAX):
            value = cells[a], cells[b]
        elif tag in (VAR, ZERO):
            value = a, b
        elif tag == CONST:
            value = aliases.get(labels[a], labels[a]), cells[b]
        elif tag in (SORT, SUCC):
            value = (cells[a],)
        elif tag in (LAM, PI):
            value = cells[a], cells[b], words[p + 3]
            width = 2
        elif tag == LET:
            value = cells[a], cells[b], cells[words[p + 2]], words[p + 3] >> 31
            width = 2
        elif tag == PROJ:
            value = cells[a], labels[b], words[p + 2]
            width = 2
        elif tag == PARAM:
            value = (labels[a],)
        elif tag in (NAT, STR, LIST):
            n = (a + 3) // 4 if tag == STR else a
            payload = words[p + 1:p + 1 + n]
            value = tuple(cells[j] for j in payload) if tag == LIST else (a, *payload)
            width += n // 2
        else:
            raise ValueError(f"unknown term tag {tag}")
        cells[i] = intern.setdefault((tag, value), len(intern))
        i += width
    if i != size or len(words) < 2 * size or root not in cells:
        raise ValueError("incomplete Lean expression")
    return cells[root]


def signatures(data, expected, reference, intern):
    magic, first, last, offset = struct.unpack_from("<8sQQQ", data)
    if magic != b"LNDUMP1\0" or sys.byteorder != "little" or not 4 <= first < last <= offset < len(data) // 8:
        raise ValueError("expected a complete little-endian LNDUMP1 export")
    words = memoryview(data)[:len(data) // 4 * 4].cast("I")
    labels = names(data, words, 2 * offset)
    bound = RUST_BOUND if reference else RATTLE_BOUND
    aliases = ALIASES if reference else {}
    result = {}
    for name, module, levels, ty in declarations(words[2 * first:2 * last], labels):
        if name != bound and name not in expected:
            continue
        if module not in ({"SeedbedPython.Funs"} if name == bound else expected[name]):
            raise ValueError(f"unexpected owner of {name}: {module}")
        renames = aliases
        if name == TABLE:
            renames = {**aliases, bound: BOUND}
        if name == bound:
            name, renames = BOUND, {}
        if name in result or not 4 <= ty < first:
            raise ValueError(f"invalid or duplicate theorem {name}")
        result[name] = module, levels, term(words[2 * ty:2 * first], labels, renames, intern)
    port_proofs.check_coverage(result.keys(), expected)
    if BOUND not in result:
        raise ValueError(f"missing proof of the array bound: {bound}")
    return result


def read(folder, expected, reference, intern):
    manifest = json.loads((folder / "manifest.json").read_text())
    port_proofs.check_sources(manifest["sources"])
    if ("implementation" in manifest) == reference or port_proofs.hashes(folder) != manifest["sha256"]:
        raise ValueError(f"wrong or changed proof dump: {folder}")
    if not reference and port_proofs.implementation_hashes(folder) != manifest["implementation"]:
        raise ValueError(f"changed Rattle implementation: {folder}")
    result = signatures((folder / "lean.dump").read_bytes(), expected, reference, intern)
    for public, private in port_examples.pairs():
        if result[public][1:] != result[private][1:]:
            raise ValueError(f"the two declarations of {public} have different types")
    return result


def compare(reference, implementation):
    expected = compare_proofs.inventory(port_proofs.LEAN)
    intern = {}
    left = read(reference, expected, True, intern)
    right = read(implementation, expected, False, intern)
    changed = sorted(str(k) for k in left.keys() | right.keys() if left.get(k) != right.get(k))
    if changed:
        raise SystemExit("different exported Lean statements: " + ", ".join(changed))
    print(f"{len(expected)} elaborated statements agree modulo shared helpers and the checked array bound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Compare theorem types in two full Lean exports")
    parser.add_argument("reference", type=Path)
    parser.add_argument("implementation", type=Path)
    args = parser.parse_args()
    compare(args.reference, args.implementation)
