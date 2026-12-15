from __future__ import annotations

import argparse
import ast
import subprocess
import sys
import unicodedata
import warnings
from pathlib import Path

from gen_tree import BUILTINS, SOURCE, Definition, Field, is_simple, read_module

warnings.simplefilter("ignore", SyntaxWarning)
ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "target" / "debug" / "examples" / "tree"
RESOURCES = ROOT / "crates" / "seedbed_python" / "resources"
FIXTURES = RESOURCES / "ast"
REJECTS = RESOURCES / "reject"
REFUSED_EXIT = 1
BYTE_ORDER_MARK = b"\xef\xbb\xbf"
SINGLETONS = {True: "True", False: "False", None: "None", Ellipsis: "Ellipsis"}
CONSTANT_KINDS = {int: "int", float: "float", complex: "complex", str: "str", bytes: "bytes"}


def asdl_fields(definitions: list[Definition]) -> tuple[dict[str, list[Field]], set[str]]:
    shapes: dict[str, list[Field]] = {}
    for definition in definitions:
        if definition.product is not None:
            shapes[definition.name] = definition.product
        for constructor in definition.constructors:
            shapes[constructor.name] = constructor.fields
    simple = {item.name for item in definitions if is_simple(item)}
    return shapes, simple


SHAPES, SIMPLE = asdl_fields(read_module(SOURCE.read_text()))


def line_starts(source: bytes) -> list[int]:
    starts = [len(BYTE_ORDER_MARK) if source.startswith(BYTE_ORDER_MARK) else 0]
    for line in source.removeprefix(BYTE_ORDER_MARK).splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    return starts


def constant_kind(value: object) -> str:
    for singleton, name in SINGLETONS.items():
        if value is singleton:
            return name
    return CONSTANT_KINDS.get(type(value), f"<{type(value).__name__}>")


class Dumper:
    def __init__(self, source: bytes) -> None:
        self.source = source
        self.starts = line_starts(source)
        self.lines: list[str] = []

    def offset(self, line: int, column: int) -> int:
        return self.starts[line - 1] + column

    def span(self, node: ast.AST) -> str:
        start = self.offset(node.lineno, node.col_offset)
        end = self.offset(node.end_lineno, node.end_col_offset)
        return f"{start}..{end}"

    def constant_span(self, value: object, owner: ast.AST) -> str:
        if not isinstance(owner, ast.Interpolation):
            return self.span(owner)
        start = self.offset(owner.lineno, owner.col_offset) + 1
        return f"{start}..{self.text_end(start, value.encode())}"

    def text_end(self, start: int, text: bytes) -> int:
        index = start
        position = 0
        while position < len(text):
            byte = self.source[index]
            if byte == text[position]:
                index += 1
                position += 1
            elif self.source[index : index + 2] == b"\r\n" and text[position] == 10:
                index += 2
                position += 1
            elif byte == 13 and text[position] == 10:
                index += 1
                position += 1
            elif byte == 35:
                while self.source[index] not in b"\r\n":
                    index += 1
            else:
                return index
        return index

    def line(self, depth: int, label: str, text: str) -> None:
        self.lines.append(f"{'  ' * depth}{label}: {text}")

    def node(self, depth: int, label: str, node: ast.AST) -> None:
        name = type(node).__name__
        positioned = "lineno" in type(node)._attributes
        self.line(depth, label, f"{name} {self.span(node)}" if positioned else name)
        for field in SHAPES[name]:
            self.field(depth + 1, field, getattr(node, field.name), node)

    def field(self, depth: int, field: Field, value: object, owner: ast.AST) -> None:
        if field.quantifier in {"*", "?*"}:
            self.line(depth, field.name, f"[{len(value)}]")
            for index, item in enumerate(value):
                self.item(depth + 1, str(index), field.kind, item, owner)
            return
        self.item(depth, field.name, field.kind, value, owner)

    def item(self, depth: int, label: str, kind: str, value: object, owner: ast.AST) -> None:
        if value is None and kind != "constant":
            self.line(depth, label, "None")
        elif kind == "constant":
            self.line(depth, label, f"{constant_kind(value)} {self.constant_span(value, owner)}")
        elif kind in BUILTINS:
            self.line(depth, label, str(value))
        elif kind in SIMPLE:
            self.line(depth, label, type(value).__name__)
        else:
            self.node(depth, label, value)


def expected(source: bytes) -> list[str]:
    dumper = Dumper(source)
    dumper.node(0, "root", ast.parse(source))
    return dumper.lines


def run(path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run([BINARY, path], capture_output=True, text=True, check=False)


def first_difference(want: list[str], have: list[str]) -> str | None:
    for index in range(max(len(want), len(have))):
        left = want[index] if index < len(want) else "<missing>"
        right = have[index] if index < len(have) else "<missing>"
        if left != right:
            return f"line {index + 1}: python `{left}`, seedbed `{right}`"
    return None


def differences(path: Path) -> list[str]:
    name = path.relative_to(ROOT)
    source = path.read_bytes()
    try:
        want = expected(source)
    except SyntaxError as error:
        return [f"{name}: python refuses it ({error.msg}, line {error.lineno}): a wrong fixture"]
    except ValueError as error:
        return [f"{name}: python refuses it ({error}): a wrong fixture"]
    done = run(path)
    if done.returncode != 0:
        return [f"{name}: seedbed exits {done.returncode}: {done.stdout.strip()}"]
    have = [unicodedata.normalize("NFKC", line) for line in done.stdout.splitlines()]
    found = first_difference(want, have)
    return [] if found is None else [f"{name}: {found}"]


def python_refuses(source: bytes) -> bool:
    try:
        ast.parse(source)
    except (SyntaxError, ValueError):
        return True
    return False


def refusals(path: Path) -> list[str]:
    rows = []
    name = path.relative_to(ROOT)
    if not python_refuses(path.read_bytes()):
        rows.append(f"{name}: python accepts it: a wrong fixture")
    code = run(path).returncode
    if code != REFUSED_EXIT:
        rows.append(f"{name}: seedbed exits {code}, not {REFUSED_EXIT}")
    return rows


def matches(relative: str, only: str) -> bool:
    if not only:
        return True
    return relative.startswith((f"{only}/", f"{only}__")) or relative == f"{only}.py"


def selected(folder: Path, only: str) -> list[Path]:
    paths = sorted(folder.rglob("*.py"))
    return [path for path in paths if matches(path.relative_to(folder).as_posix(), only)]


def main() -> int:
    parser = argparse.ArgumentParser(description="Compare seedbed's trees with python's ast.")
    parser.add_argument("--only", default="")
    only = parser.parse_args().only.rstrip("/")
    missing = [folder for folder in (FIXTURES, REJECTS) if not folder.is_dir()]
    for folder in missing:
        print(f"{folder.relative_to(ROOT)} is missing")
    if missing:
        return 1
    fixtures = selected(FIXTURES, only)
    rejects = selected(REJECTS, only)
    rows = [row for path in fixtures for row in differences(path)]
    rows += [row for path in rejects for row in refusals(path)]
    for row in rows:
        print(row)
    if not fixtures and not rejects:
        print(f"no fixture under resources/ast or resources/reject matches `{only}`")
        return 1
    if not rows:
        print(f"{len(fixtures)} fixtures match python's ast, {len(rejects)} refused by both")
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
