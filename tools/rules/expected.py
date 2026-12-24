from __future__ import annotations

import ast
import re
import unicodedata
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import pairwise, takewhile
from pathlib import Path


@dataclass(frozen=True)
class Difference:
    only_in: str
    source: Path
    path: str
    line: int
    message: str
    ours: frozenset[tuple[int, str]]
    theirs: frozenset[tuple[int, str]]


Predicate = Callable[[Difference], bool]
HELD = re.compile(r"(\S+) holds (\d+) local names \(at most 8\)")
FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)
DEFINITIONS = (*FUNCTIONS, ast.ClassDef)
CLOSED = (*DEFINITIONS, ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


@lru_cache(maxsize=32)
def functions(source: Path) -> dict[tuple[int, str], ast.FunctionDef | ast.AsyncFunctionDef]:
    nodes = ast.walk(ast.parse(source.read_bytes()))
    return {(node.lineno, node.name): node for node in nodes if isinstance(node, FUNCTIONS)}


def stored(roots: list[ast.AST]) -> set[str]:
    names: set[str] = set()
    waiting = list(roots)
    while waiting:
        node = waiting.pop()
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            names.add(node.id)
        waiting.extend(child for child in ast.iter_child_nodes(node) if not isinstance(child, CLOSED))
    return names


def direct_definition_names(difference: Difference) -> bool:
    message = HELD.fullmatch(difference.message)
    if message is None:
        return False
    body = functions(difference.source)[difference.line, message[1]].body
    own = stored([statement for statement in body if not isinstance(statement, CLOSED)])
    entered = own | stored([statement for statement in body if isinstance(statement, DEFINITIONS)])
    counted = entered if difference.only_in == "reference" else own
    return len(own) < len(entered) and int(message[2]) == len(counted)


SIGNATURE = re.compile(r"(\S+) mentions Any in its signature")
VARIABLE = "annotation mentions Any"


def mentions_any(annotation: ast.expr) -> bool:
    for node in ast.walk(annotation):
        if isinstance(node, ast.Name) and node.id == "Any":
            return True
        if isinstance(node, ast.Attribute) and node.attr == "Any":
            return True
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and "Any" in node.value:
            return True
    return False


@lru_cache(maxsize=32)
def variables(source: Path) -> dict[int, ast.expr]:
    nodes = ast.walk(ast.parse(source.read_bytes()))
    return {node.lineno: node.annotation for node in nodes if isinstance(node, ast.AnnAssign)}


def signature(function: ast.FunctionDef | ast.AsyncFunctionDef) -> list[ast.expr]:
    taken = function.args
    every = [*taken.posonlyargs, *taken.args, *taken.kwonlyargs, taken.vararg, taken.kwarg]
    annotations = [argument.annotation for argument in every if argument is not None]
    return [annotation for annotation in [*annotations, function.returns] if annotation is not None]


def any_mention(difference: Difference) -> bool:
    if difference.only_in != "reference":
        return False
    if difference.message == VARIABLE:
        annotation = variables(difference.source).get(difference.line)
        return annotation is not None and mentions_any(annotation)
    found = SIGNATURE.fullmatch(difference.message)
    if found is None:
        return False
    function = functions(difference.source).get((difference.line, found[1]))
    return function is not None and any(map(mentions_any, signature(function)))


SIGNATURE = re.compile(r"(\S+) mentions Any in its signature")
VARIABLE = "annotation mentions Any"


def mentions_any(annotation: ast.expr) -> bool:
    for node in ast.walk(annotation):
        if isinstance(node, ast.Name) and node.id == "Any":
            return True
        if isinstance(node, ast.Attribute) and node.attr == "Any":
            return True
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and "Any" in node.value:
            return True
    return False


@lru_cache(maxsize=32)
def variables(source: Path) -> dict[int, ast.expr]:
    nodes = ast.walk(ast.parse(source.read_bytes()))
    return {node.lineno: node.annotation for node in nodes if isinstance(node, ast.AnnAssign)}


def signature(function: ast.FunctionDef | ast.AsyncFunctionDef) -> list[ast.expr]:
    taken = function.args
    every = [*taken.posonlyargs, *taken.args, *taken.kwonlyargs, taken.vararg, taken.kwarg]
    annotations = [argument.annotation for argument in every if argument is not None]
    return [annotation for annotation in [*annotations, function.returns] if annotation is not None]


def any_mention(difference: Difference) -> bool:
    if difference.only_in != "reference":
        return False
    if difference.message == VARIABLE:
        annotation = variables(difference.source).get(difference.line)
        return annotation is not None and mentions_any(annotation)
    found = SIGNATURE.fullmatch(difference.message)
    if found is None:
        return False
    function = functions(difference.source).get((difference.line, found[1]))
    return function is not None and any(map(mentions_any, signature(function)))


SUPPRESSION = re.compile(r"#\s*(noqa\b|type:\s*ignore|(?:ruff|flake8|mypy|pylint|pyright|isort|fmt):)", re.IGNORECASE)


def source_line(difference: Difference) -> str:
    return difference.source.read_bytes().splitlines()[difference.line - 1].decode()


REWORDED: dict[str, str] = {
    "no-comments": "comment: ",
}


def suppression_comment(difference: Difference) -> bool:
    text = difference.message.removeprefix(REWORDED["no-comments"])
    found = SUPPRESSION.search(text) is not None
    return difference.only_in == "reference" and found and text in source_line(difference)


BLOCKS = (ast.If, ast.For, ast.AsyncFor, ast.While, ast.Try, ast.TryStar, ast.With, ast.AsyncWith, ast.Match)
ENDED = "this needs a blank line above it, the block ended"


@dataclass(frozen=True)
class Sibling:
    field: str
    earlier: ast.stmt
    later: ast.stmt


def first_line(statement: ast.stmt) -> int:
    decorators = getattr(statement, "decorator_list", [])
    return decorators[0].lineno if decorators else statement.lineno


@cache
def siblings(source: Path) -> dict[int, Sibling]:
    return {
        first_line(later): Sibling(field, earlier, later)
        for node in ast.walk(ast.parse(source.read_bytes()))
        for field, value in ast.iter_fields(node)
        if isinstance(value, list) and value and isinstance(value[0], ast.stmt)
        for earlier, later in pairwise(value)
    }


@cache
def source_lines(source: Path) -> list[str]:
    return source.read_text().split("\n")


def below_the_blank(difference: Difference) -> str:
    rest = source_lines(difference.source)[difference.line :]
    return next((line.strip() for line in rest if line.strip()), "")


def blank_above_the_comments(difference: Difference) -> bool:
    above = [line.strip() for line in source_lines(difference.source)[: difference.line - 1]]
    gap = list(takewhile(lambda line: not line or line.startswith("#"), reversed(above)))
    return bool(gap) and gap[0].startswith("#") and "" in gap


def comment_in_the_gap(difference: Difference) -> bool:
    if difference.only_in == "seedbed":
        return below_the_blank(difference).startswith("#")
    return blank_above_the_comments(difference)


def decorator_below_the_blank(difference: Difference) -> bool:
    return difference.only_in == "seedbed" and below_the_blank(difference).startswith("@")


def decorated_statement(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    return difference.only_in == "seedbed" and found is not None and bool(getattr(found.later, "decorator_list", []))


def decorated_after_a_block(difference: Difference) -> bool:
    return difference.message == ENDED and decorated_statement(difference)


def list_the_reference_skips(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    return difference.only_in == "seedbed" and found is not None and found.field in ("orelse", "finalbody")


def except_star_block(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    if difference.only_in != "seedbed" or found is None:
        return False
    block = found.earlier if difference.message == ENDED else found.later
    return isinstance(block, ast.TryStar)


SHAPED = re.compile(r"name (\S+) (?:is a single letter|welds )\b.*")


def shaped_name(difference: Difference) -> str | None:
    found = SHAPED.fullmatch(difference.message)
    return None if found is None else found[1]


@cache
def parameters_below_their_signature(source: Path) -> set[tuple[str, int, int]]:
    return {
        (parameter.arg, node.lineno, parameter.lineno)
        for node in ast.walk(ast.parse(source.read_bytes()))
        if isinstance(node, (*FUNCTIONS, ast.Lambda))
        for parameter in ast.walk(node.args)
        if isinstance(parameter, ast.arg) and parameter.lineno != node.lineno
    }


def parameter_line(difference: Difference) -> bool:
    name = shaped_name(difference)
    theirs = difference.only_in == "reference"
    other = difference.ours if theirs else difference.theirs
    for found, signature, written in parameters_below_their_signature(difference.source):
        here, there = (signature, written) if theirs else (written, signature)
        if found == name and here == difference.line and (there, difference.message) in other:
            return True
    return False


def name_as_written(difference: Difference) -> bool:
    name = shaped_name(difference)
    if name is None:
        return False
    if difference.only_in == "seedbed":
        return unicodedata.normalize("NFKC", name) != name and name in source_line(difference)
    words = re.findall(r"\w+", source_line(difference))
    return any(word != name and unicodedata.normalize("NFKC", word) == name for word in words)


EXPECTED: dict[str, dict[str, Predicate]] = {
    "blank-after-def": {
        "comment-in-the-gap": comment_in_the_gap,
        "decorated-first-statement": decorator_below_the_blank,
    },
    "blank-after-return": {"decorated-next-statement": decorated_statement},
    "block-spacing": {
        "decorated-after-a-block": decorated_after_a_block,
        "except-star": except_star_block,
        "orelse-and-finalbody": list_the_reference_skips,
    },
    "function-size": {"names-of-a-nested-definition": direct_definition_names},
    "names": {"name-as-written": name_as_written, "parameter-line": parameter_line},
    "no-comments": {"suppression-comment": suppression_comment},
    "untyped-collections": {"any-in-signature": any_mention},
    "untyped-collections": {"any-in-signature": any_mention},
}
