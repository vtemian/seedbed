from __future__ import annotations

import ast
import builtins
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
    place = 1 if difference.only_in == "reference" else 2
    return any(
        found[0] == shaped_name(difference) and found[place] == difference.line
        for found in parameters_below_their_signature(difference.source)
    )


def name_as_written(difference: Difference) -> bool:
    name = shaped_name(difference)
    if name is None:
        return False
    if difference.only_in == "seedbed":
        return unicodedata.normalize("NFKC", name) != name and name in source_line(difference)
    words = re.findall(r"\w+", source_line(difference))
    return any(word != name and unicodedata.normalize("NFKC", word) == name for word in words)


ONE_STATEMENT = re.compile(r"'(\S+)' is one statement")
TOO_SHORT = re.compile(r"(private|nested) '(\S+)' has \d+ statement.*")
COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
SCOPES = (*FUNCTIONS, ast.ClassDef, ast.Lambda, *COMPREHENSIONS)
BLOCKS = (ast.If, ast.For, ast.AsyncFor, ast.While, ast.Try, ast.TryStar, ast.With, ast.AsyncWith, ast.Match)


@dataclass(frozen=True)
class Load:
    name: str
    scope: ast.AST
    node: ast.expr
    called: bool


@dataclass(frozen=True)
class Scoped:
    tree: ast.Module
    parents: dict[ast.AST, ast.AST]
    bound: dict[ast.AST, set[str]]
    loads: list[Load]
    imported: set[str]

    def scope(self, node: ast.AST) -> ast.AST:
        above = self.parents[node]
        while not isinstance(above, (*SCOPES, ast.Module)):
            above = self.parents[above]
        return above


def bound_by(node: ast.AST) -> list[str]:
    if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
        return [node.id]
    if isinstance(node, ast.arg):
        return [node.arg]
    if isinstance(node, DEFINITIONS):
        return [node.name]
    if isinstance(node, ast.alias):
        return [node.asname or node.name.partition(".")[0]]
    if isinstance(node, ast.ExceptHandler) and node.name:
        return [node.name]
    return []


@cache
def scoped(source: Path) -> Scoped:
    tree = ast.parse(source.read_bytes())
    parents = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
    found = Scoped(tree, parents, {}, [], set())
    for node in parents:
        for name in bound_by(node):
            found.bound.setdefault(found.scope(node), set()).add(name)
        if isinstance(node, ast.alias):
            found.imported.add(node.asname or node.name.partition(".")[0])
    callees = {node.func for node in parents if isinstance(node, ast.Call)}
    for node in parents:
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            found.loads.append(Load(node.id, resolved(found, node.id, found.scope(node)), node, node in callees))
    return found


def resolved(file: Scoped, name: str, scope: ast.AST) -> ast.AST:
    inner = scope
    while not isinstance(scope, ast.Module):
        if name in file.bound.get(scope, ()) and (scope is inner or not isinstance(scope, ast.ClassDef)):
            return scope
        scope = file.scope(scope)
    return scope


def definition(difference: Difference, name: str) -> tuple[Scoped, ast.AST]:
    file = scoped(difference.source)
    found = next(
        node
        for node in file.parents
        if isinstance(node, FUNCTIONS) and node.name == name and node.lineno == difference.line
    )
    return file, found


def tree_of(difference: Difference) -> Path:
    return Path(str(difference.source).removesuffix(difference.path))


def dotted_imports(file: Scoped, source: Path, tree: Path) -> dict[str, set[str]]:
    package = source.relative_to(tree).parts[:-1]
    found: dict[str, set[str]] = {}
    for node in file.parents:
        if isinstance(node, ast.Import):
            for alias in node.names:
                first = alias.name.partition(".")[0]
                found.setdefault(alias.asname or first, set()).add(alias.name if alias.asname else first)
        if isinstance(node, ast.ImportFrom):
            above = package[: max(len(package) - node.level + 1, 0)] if node.level else ()
            base = [*above, *filter(None, [node.module])]
            for alias in node.names:
                found.setdefault(alias.asname or alias.name, set()).add(".".join([*base, alias.name]))
    return found


@cache
def outside_attributes(tree: Path) -> dict[str, set[str]]:
    names: dict[str, set[str]] = {}
    for source in tree.rglob("*.py"):
        try:
            file = scoped(source)
        except (SyntaxError, ValueError, RecursionError):
            continue
        imports = dotted_imports(file, source, tree)
        callees = {node.func for node in file.parents if isinstance(node, ast.Call)}
        classes = {node.name for node in file.parents if isinstance(node, ast.ClassDef)}
        for node in file.parents:
            if not isinstance(node, ast.Attribute) or node in callees or not isinstance(node.ctx, ast.Load):
                continue
            root = node.value
            middle: list[str] = []
            while isinstance(root, ast.Attribute):
                middle.insert(0, root.attr)
                root = root.value
            if not isinstance(root, ast.Name) or root.id in file.imported | classes or hasattr(builtins, root.id):
                targets = imports.get(root.id, set()) if isinstance(root, ast.Name) else set()
                owners = {".".join([target, *middle]) for target in targets} or {""}
                names.setdefault(node.attr, set()).update(owners)
    return names


@cache
def shadowed_imports(tree: Path) -> dict[str, set[str]]:
    names: dict[str, set[str]] = {}
    for source in tree.rglob("*.py"):
        try:
            file = scoped(source)
        except (SyntaxError, ValueError, RecursionError):
            continue
        imports = dotted_imports(file, source, tree)
        for load in file.loads:
            if load.name in file.imported and not load.called and not isinstance(load.scope, ast.Module):
                imported_here = any(
                    isinstance(node, ast.alias) and load.name in bound_by(node) and file.scope(node) is load.scope
                    for node in file.parents
                )
                targets = imports.get(load.name, set()) if imported_here else set()
                owners = {target.rpartition(".")[0] for target in targets}
                names.setdefault(load.name, set()).update(owners or {""})
    return names


def is_the_module(difference: Difference, dotted: str) -> bool:
    parts = [part for part in Path(difference.path).with_suffix("").parts if part != "__init__"]
    wanted = dotted.split(".")
    return parts[-len(wanted) :] == wanted


def read_elsewhere(difference: Difference, file: Scoped, found: ast.AST, name: str) -> bool:
    tree = tree_of(difference)
    owners = outside_attributes(tree).get(name, set()) | shadowed_imports(tree).get(name, set())
    at_module_level = isinstance(file.scope(found), ast.Module)
    return any(not (at_module_level and is_the_module(difference, owner)) for owner in owners)


def is_under_a_block(file: Scoped, node: ast.AST) -> bool:
    above = file.parents[node]
    while not isinstance(above, (*DEFINITIONS, ast.Module)):
        if isinstance(above, BLOCKS):
            return True
        above = file.parents[above]
    return False


def set_from_a_function(file: Scoped, name: str) -> bool:
    return any(isinstance(node, ast.Global) and name in node.names for node in file.parents)


def has_an_alternative(file: Scoped, found: ast.AST, name: str) -> bool:
    home = file.scope(found)
    if isinstance(home, ast.Module) and set_from_a_function(file, name):
        return True
    others = [
        node
        for node in file.parents
        if node is not found
        and name in bound_by(node)
        and not (isinstance(node, ast.Name) and isinstance(node.ctx, ast.Del))
        and file.scope(node) is home
    ]
    return bool(others) and any(is_under_a_block(file, node) for node in [found, *others])


def loads_of(file: Scoped, found: ast.AST, name: str) -> tuple[list[Load], list[Load]]:
    home = file.scope(found)
    same = [load for load in file.loads if load.name == name]
    return [load for load in same if load.scope is home], [load for load in same if load.scope is not home]


def of_the_definition(file: Scoped, found: ast.AST, name: str, load: Load) -> bool:
    home = file.scope(found)
    if load.node.lineno < found.lineno:
        return not any(isinstance(node, ast.arg) and node.arg == name and file.scope(node) is home for node in file.parents)
    return not any(
        isinstance(node, ast.Name)
        and isinstance(node.ctx, ast.Store)
        and node.id == name
        and found.lineno < node.lineno < load.node.lineno
        and file.scope(node) is home
        for node in file.parents
    )


def read_of_another_binding(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message)
    if difference.only_in != "seedbed" or message is None:
        return False
    name = message[1]
    file, found = definition(difference, name)
    if has_an_alternative(file, found, name):
        return False
    own, others = loads_of(file, found, name)
    reads = [load for load in own if not load.called]
    if any(of_the_definition(file, found, name, load) for load in reads):
        return False
    if reads or any(not load.called for load in others):
        return True
    return read_elsewhere(difference, file, found, name)


def use_of_another_binding(difference: Difference) -> bool:
    message = TOO_SHORT.fullmatch(difference.message)
    if difference.only_in != "seedbed" or message is None:
        return False
    name = message[2]
    file, found = definition(difference, name)
    if has_an_alternative(file, found, name):
        return False
    own, others = loads_of(file, found, name)
    current = [load for load in own if of_the_definition(file, found, name, load)]
    if len(current) != 1 or not current[0].called:
        return False
    if len(own) > 1 or others or name in file.imported:
        return True
    attributes = any(isinstance(node, ast.Attribute) and node.attr == name for node in file.parents)
    return attributes or name in outside_attributes(tree_of(difference))


def bound_another_way(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message) or TOO_SHORT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    name = message[message.lastindex or 1]
    file, found = definition(difference, name)
    return has_an_alternative(file, found, name)


def defines_in_its_body(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message) or TOO_SHORT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    body = definition(difference, message[message.lastindex or 1])[1].body
    return any(isinstance(statement, (*DEFINITIONS, ast.TryStar)) for statement in body)


def bare_not_implemented(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    statement = definition(difference, message[1])[1].body[0]
    return (
        isinstance(statement, ast.Raise)
        and isinstance(statement.exc, ast.Name)
        and statement.exc.id == "NotImplementedError"
    )


@cache
def froms(tree: Path) -> set[tuple[str, str]]:
    found: set[tuple[str, str]] = set()
    for source in tree.rglob("*.py"):
        try:
            file = scoped(source)
        except (SyntaxError, ValueError, RecursionError):
            continue
        found |= {
            ((node.module or "").rpartition(".")[2], alias.name)
            for node in file.parents
            if isinstance(node, ast.ImportFrom)
            for alias in node.names
        }
    return found


def module_stem(difference: Difference) -> str:
    source = difference.source
    return source.parent.name if source.stem == "__init__" else source.stem


def star_imported(difference: Difference) -> bool:
    message = TOO_SHORT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None or message[2].startswith("_"):
        return False
    file, found = definition(difference, message[2])
    stars = (module_stem(difference), "*") in froms(tree_of(difference))
    return isinstance(file.scope(found), ast.Module) and stars


def read_through_a_re_export(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    file, found = definition(difference, message[1])
    tree = tree_of(difference)
    exported = (module_stem(difference), message[1]) in froms(tree)
    return isinstance(file.scope(found), ast.Module) and exported and message[1] in outside_attributes(tree)


def class_of(file: Scoped, found: ast.AST) -> ast.ClassDef | None:
    scope = file.scope(found)
    return scope if isinstance(scope, ast.ClassDef) else None


def passed_in_the_class_body(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    file, found = definition(difference, message[1])
    owner = class_of(file, found)
    return owner is not None and any(
        load.name == message[1] and load.scope is owner and not load.called for load in file.loads
    )


def method_under_a_block(difference: Difference) -> bool:
    message = ONE_STATEMENT.fullmatch(difference.message)
    if difference.only_in != "reference" or message is None:
        return False
    file, found = definition(difference, message[1])
    return class_of(file, found) is not None and not isinstance(file.parents[found], ast.ClassDef)


def nested_under_a_block(difference: Difference) -> bool:
    message = TOO_SHORT.fullmatch(difference.message)
    if message is None or message[1] != ("nested" if difference.only_in == "seedbed" else "private"):
        return False
    file, found = definition(difference, message[2])
    return isinstance(file.scope(found), FUNCTIONS) and not isinstance(file.parents[found], FUNCTIONS)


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
    "one-liners": {
        "bare-not-implemented": bare_not_implemented,
        "bound-another-way": bound_another_way,
        "definition-as-the-statement": defines_in_its_body,
        "method-under-a-block": method_under_a_block,
        "passed-in-the-class-body": passed_in_the_class_body,
        "read-of-another-binding": read_of_another_binding,
        "read-through-a-re-export": read_through_a_re_export,
    },
    "short-functions": {
        "bound-another-way": bound_another_way,
        "compound-statement-in-the-body": defines_in_its_body,
        "imported-by-a-star": star_imported,
        "nested-under-a-block": nested_under_a_block,
        "use-of-another-binding": use_of_another_binding,
    },
    "untyped-collections": {"any-in-signature": any_mention},
}
