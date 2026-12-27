from __future__ import annotations

import ast
import re

from ruff_difference import Difference, Predicate
from ruff_scopes import FUNCTIONS, Module, called_name, own_nodes, read

WORD = re.compile(r"\w+")
TYPING_CALLS = ("cast", "NewType", "TypeAliasType")
REVISITED: tuple[tuple[type[ast.expr | ast.stmt], ...], ...] = (
    (ast.For, ast.AsyncFor),
    (ast.Lambda,),
)


def word_at(lines: list[str], difference: Difference) -> str:
    found = WORD.match(lines[difference.line - 1][difference.column - 1 :])
    return "" if found is None else found[0]


def is_annotated_in_parentheses(node: ast.AST, name: str) -> bool:
    return (
        isinstance(node, ast.AnnAssign)
        and node.value is None
        and not node.simple
        and isinstance(node.target, ast.Name)
        and node.target.id == name
    )


def annotated_in_parentheses(difference: Difference) -> bool:
    module = read(difference)
    if module is None:
        return False
    name = word_at(module.lines, difference)
    scopes = module.scopes_at((difference.line, difference.column))
    readable = [scope for scope in scopes if scope is scopes[0] or not isinstance(scope, ast.ClassDef)]
    return any(is_annotated_in_parentheses(node, name) for scope in readable for node in own_nodes(scope))


def parenthesized_by_seedbed(difference: Difference) -> bool:
    return difference.only_in == "seedbed" and annotated_in_parentheses(difference)


def parenthesized_by_ruff(difference: Difference) -> bool:
    return difference.only_in == "ruff" and annotated_in_parentheses(difference)


def annotating_in_parentheses(difference: Difference) -> bool:
    if difference.only_in != "ruff":
        return False
    lines = difference.source.read_text(encoding="utf-8").split("\n")
    name = word_at(lines, difference)
    line = lines[difference.line - 1]
    return bool(name) and bool(re.match(rf"^\s*\({name}\)\s*:[^=]*$", line))


def a_mangled_global(difference: Difference) -> bool:
    if difference.only_in != "ruff":
        return False
    text = difference.source.read_text(encoding="utf-8")
    name = word_at(text.split("\n"), difference)
    found = re.match(r"^_([A-Za-z][A-Za-z0-9]*)(__\w+)$", name)
    if found is None:
        return False
    owner, private = found[1], found[2]
    return bool(
        re.search(rf"^\s*class {owner}\b", text, re.MULTILINE)
        and re.search(rf"^\s*global {private}\b", text, re.MULTILINE)
    )


def a_definition_that_declares_itself_global(difference: Difference) -> bool:
    if difference.only_in != "ruff":
        return False
    lines = difference.source.read_text(encoding="utf-8").split("\n")
    name = word_at(lines, difference)
    head = lines[difference.line - 1]
    if not re.match(rf"^\s*((async )?def|class) {name}\b", head):
        return False
    indent = len(head) - len(head.lstrip())
    for line in lines[difference.line :]:
        if line.strip() and len(line) - len(line.lstrip()) <= indent:
            break
        if re.match(rf"^\s*global {name}\b", line):
            return True
    return False


def binds(node: ast.AST, name: str) -> bool:
    if isinstance(node, ast.alias):
        return (node.asname or node.name.split(".")[0]) == name
    return isinstance(node, ast.Name) and node.id == name and isinstance(node.ctx, ast.Store)


def a_global_after_its_assignment(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "ruff" or module is None:
        return False
    place = (difference.line, difference.column)
    name = word_at(module.lines, difference)
    nodes = list(own_nodes(module.scopes_at(place)[0]))
    declares = any(
        isinstance(node, ast.Global) and name in node.names and module.start(node) < place <= module.end(node)
        for node in nodes
    )
    return declares and any(
        binds(node, name) and module.start(node) < place
        for node in nodes
        if isinstance(node, (ast.alias, ast.Name))
    )


def spread_names(function: ast.AST) -> set[int]:
    return {
        id(read)
        for call in ast.walk(function)
        if isinstance(call, ast.Call) and called_name(call.func) in TYPING_CALLS
        for keyword in call.keywords
        if keyword.arg is None
        for read in ast.walk(keyword.value)
    }


def is_assigned_at(module: Module, function: ast.AST, difference: Difference) -> bool:
    place = (difference.line, difference.column)
    return any(
        isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store) and module.start(node) == place
        for node in own_nodes(function)
    )


def spread_into_a_typing_call(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "ruff" or module is None:
        return False
    name = word_at(module.lines, difference)
    function = module.scopes_at((difference.line, difference.column))[0]
    if not is_assigned_at(module, function, difference):
        return False
    spread = spread_names(function)
    reads = [
        id(node)
        for node in ast.walk(function)
        if isinstance(node, ast.Name) and node.id == name and isinstance(node.ctx, ast.Load)
    ]
    return bool(reads) and all(read in spread for read in reads)


def spellings(module: Module, name: str) -> set[str]:
    aliases = [
        alias.asname
        for node in ast.walk(module.tree)
        if isinstance(node, ast.ImportFrom)
        for alias in node.names
        if alias.name == name and alias.asname
    ]
    return {name, *aliases}


def depth_and_guard(module: Module, node: ast.expr | ast.stmt) -> tuple[int, bool]:
    around = [scope for scope in module.scopes_at(module.start(node)) if scope is not node]
    functions = [scope for scope in around if isinstance(scope, FUNCTIONS)]
    unchecked = spellings(module, "no_type_check")
    guarded = [
        scope
        for scope in functions
        if not isinstance(scope, ast.Lambda)
        and any(called_name(decorator) in unchecked for decorator in scope.decorator_list)
    ]
    return len(functions), bool(guarded)


def after_an_unchecked_function(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "seedbed" or module is None:
        return False
    if difference.both or difference.theirs:
        return False
    for kinds in REVISITED:
        found = [node for node in ast.walk(module.tree) if isinstance(node, kinds)]
        if found:
            places = [(*depth_and_guard(module, node), module.start(node)) for node in found]
            return max(places, key=lambda place: (place[0], place[2]))[1]
    return False


def is_private(name: str) -> bool:
    return name.startswith("__") and not name.endswith("__")


def is_in_mangling_class(module: Module, node: ast.expr) -> bool:
    scopes = module.scopes_at(module.start(node))
    owner = next((scope for scope in scopes if isinstance(scope, ast.ClassDef)), None)
    return owner is not None and bool(owner.name.strip("_"))


def mangled(module: Module, node: ast.expr) -> str:
    scopes = module.scopes_at(module.start(node))
    owner = next(scope.name for scope in scopes if isinstance(scope, ast.ClassDef))
    name = node.id if isinstance(node, ast.Name) else ""
    return f"_{owner.lstrip('_')}{name}"


def parameter_names(scope: ast.AST) -> list[str]:
    if not isinstance(scope, FUNCTIONS):
        return []
    return [node.arg for node in ast.walk(scope.args) if isinstance(node, ast.arg)]


def is_bound_around(module: Module, node: ast.expr, name: str) -> bool:
    inner = [scope for scope in module.scopes_at(module.start(node)) if not isinstance(scope, ast.Module)]
    return any(
        name in parameter_names(scope) or any(name in bound_names(own) for own in own_nodes(scope)) for scope in inner
    )


def bound_names(node: ast.AST) -> list[str]:
    if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
        return [node.id]
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return [node.name]
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        return [alias.asname or alias.name for alias in node.names]
    return []


def a_private_name_read_in_a_class(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "seedbed" or module is None:
        return False
    place = (difference.line, difference.column)
    found = [
        node
        for node in ast.walk(module.tree)
        if isinstance(node, ast.Name) and is_private(node.id) and module.start(node) == place
    ]
    if not found or not is_in_mangling_class(module, found[0]):
        return False
    if is_bound_around(module, found[0], found[0].id):
        return False
    bound = {name for node in own_nodes(module.tree) for name in bound_names(node)}
    return found[0].id in bound and mangled(module, found[0]) not in bound


def a_private_import_read_in_a_class(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "seedbed" or module is None:
        return False
    place = (difference.line, difference.column)
    names = [
        node.asname or node.name
        for node in ast.walk(module.tree)
        if isinstance(node, ast.alias) and module.start(node) <= place < module.end(node)
    ]
    if not names or not is_private(names[0]):
        return False
    if any(isinstance(scope, ast.ClassDef) and scope.name.strip("_") for scope in module.scopes_at(place)):
        return False
    reads = [node for node in ast.walk(module.tree) if isinstance(node, ast.Name) and node.id == names[0]]
    return bool(reads) and all(is_in_mangling_class(module, node) for node in reads)


EXPECTED: dict[str, dict[str, Predicate]] = {
    "redefined-while-unused": {
        "a-definition-that-declares-itself-global": a_definition_that_declares_itself_global,
        "a-global-after-its-assignment": a_global_after_its_assignment,
    },
    "undefined-local-with-import-star-usage": {
        "a-parenthesized-annotation": parenthesized_by_seedbed,
    },
    "undefined-name": {
        "a-parenthesized-annotation": parenthesized_by_ruff,
        "a-mangled-global": a_mangled_global,
        "after-an-unchecked-function": after_an_unchecked_function,
        "a-private-name-read-in-a-class": a_private_name_read_in_a_class,
    },
    "unused-annotation": {
        "a-parenthesized-annotation": annotating_in_parentheses,
    },
    "unused-import": {
        "a-private-name-read-in-a-class": a_private_import_read_in_a_class,
    },
    "unused-variable": {
        "a-dict-spread-into-a-typing-call": spread_into_a_typing_call,
    },
}
