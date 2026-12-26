from __future__ import annotations

import ast
from collections.abc import Iterator
from dataclasses import dataclass

from ruff_difference import Difference

FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)
SCOPES = (*FUNCTIONS, ast.ClassDef, ast.Module)


@dataclass(frozen=True)
class Module:
    tree: ast.Module
    lines: list[str]

    def start(self, node: ast.expr | ast.stmt | ast.alias) -> tuple[int, int]:
        before = self.lines[node.lineno - 1].encode()[: node.col_offset].decode()
        return node.lineno, len(before) + 1

    def scopes_at(self, place: tuple[int, int]) -> list[ast.AST]:
        found: list[ast.AST] = [self.tree]
        for node in ast.walk(self.tree):
            if isinstance(node, (*FUNCTIONS, ast.ClassDef)) and self.start(node) <= place <= self.end(node):
                found.append(node)
        return found[::-1]

    def end(self, node: ast.expr | ast.stmt | ast.alias) -> tuple[int, int]:
        line, column = node.end_lineno or node.lineno, node.end_col_offset or 0
        return line, len(self.lines[line - 1].encode()[:column].decode()) + 1


def read(difference: Difference) -> Module | None:
    source = difference.source.read_text(encoding="utf-8-sig")
    try:
        return Module(ast.parse(source), source.split("\n"))
    except SyntaxError:
        return None


def own_nodes(scope: ast.AST) -> Iterator[ast.AST]:
    waiting = list(ast.iter_child_nodes(scope))
    while waiting:
        node = waiting.pop()
        yield node
        if not isinstance(node, SCOPES):
            waiting.extend(ast.iter_child_nodes(node))


def called_name(node: ast.expr) -> str | None:
    if isinstance(node, ast.Attribute):
        return node.attr
    return node.id if isinstance(node, ast.Name) else None
