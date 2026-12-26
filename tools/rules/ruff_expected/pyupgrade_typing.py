from __future__ import annotations

import ast
import io
import tokenize
from collections.abc import Iterator
from functools import partial

from ruff_difference import Difference, Predicate
from ruff_scopes import called_name, read

LAYOUT = (tokenize.NL, tokenize.NEWLINE, tokenize.COMMENT, tokenize.INDENT, tokenize.DEDENT)


def around(difference: Difference) -> tuple[list[tokenize.TokenInfo], int] | None:
    source = difference.source.read_text(encoding="utf-8-sig")
    tokens = [token for token in tokenize.generate_tokens(io.StringIO(source).readline) if token.type not in LAYOUT]
    wanted = (difference.line, difference.column - 1)
    found = next((at for at, token in enumerate(tokens) if token.start == wanted), None)
    if found is None or tokens[found].type != tokenize.STRING:
        return None
    return tokens, found


def type_expressions(node: ast.AST) -> Iterator[ast.expr]:
    if isinstance(node, (ast.arg, ast.AnnAssign)) and node.annotation is not None:
        yield node.annotation
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.returns is not None:
        yield node.returns
    if isinstance(node, ast.TypeAlias):
        yield node.value
    if isinstance(node, ast.AnnAssign) and node.value is not None and called_name(node.annotation) == "TypeAlias":
        yield node.value
    if isinstance(node, ast.Call) and called_name(node.func) == "cast":
        yield from node.args[:1]
    if isinstance(node, ast.Call) and called_name(node.func) == "TypeVar":
        yield from node.args[1:]
        yield from (keyword.value for keyword in node.keywords if keyword.arg == "bound")


def hides(text: str, wanted: str) -> bool:
    try:
        parsed = ast.parse(text, mode="eval")
    except SyntaxError:
        return False
    names = [node for node in ast.walk(parsed) if isinstance(node, ast.Name)]
    names.sort(key=lambda node: node.col_offset)
    subscripts = [node.value for node in ast.walk(parsed) if isinstance(node, ast.Subscript)]
    is_used = any(called_name(value) == wanted for value in subscripts)
    return is_used and names[-1].id != wanted


def annotation_of_several_strings(wanted: str, difference: Difference) -> bool:
    found = around(difference)
    module = read(difference)
    if difference.only_in != "seedbed" or found is None or module is None:
        return False
    tokens, at = found
    if tokens[at + 1].type != tokenize.STRING:
        return False
    place = (difference.line, difference.column)
    return any(
        isinstance(part, ast.Constant)
        and isinstance(part.value, str)
        and module.start(part) == place
        and hides(part.value, wanted)
        for node in ast.walk(module.tree)
        for annotation in type_expressions(node)
        for part in ast.walk(annotation)
    )


def several_strings(wanted: str) -> dict[str, Predicate]:
    return {"annotation-of-several-strings": partial(annotation_of_several_strings, wanted)}


EXPECTED: dict[str, dict[str, Predicate]] = {
    "non-pep604-annotation-union": several_strings("Union"),
    "non-pep604-annotation-optional": several_strings("Optional"),
}
