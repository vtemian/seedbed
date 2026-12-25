from __future__ import annotations

import ast
import builtins
import importlib
import re
import sys
import unicodedata
from collections.abc import Callable
from corpus import CORPUS
from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import pairwise, takewhile
from pathlib import Path
from types import ModuleType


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
    return written_otherwise(difference, shaped_name(difference))


UNTYPED = re.compile(r"parameter (\S+) is annotated object or Any\b.*")
NESTED_TYPE = "a tuple type is a type argument, or a list sits in a list or tuple"
SEQUENCE_TYPES = ("list", "tuple", "Sequence")


@cache
def keyword_parameters(source: Path) -> set[tuple[int, str]]:
    return {
        (node.args.kwarg.lineno, node.args.kwarg.arg)
        for node in ast.walk(ast.parse(source.read_bytes()))
        if isinstance(node, FUNCTIONS) and node.args.kwarg is not None
    }


def keyword_arguments(difference: Difference) -> bool:
    found = UNTYPED.fullmatch(difference.message)
    if difference.only_in != "seedbed" or found is None:
        return False
    return (difference.line, found[1]) in keyword_parameters(difference.source)


def own_any(difference: Difference) -> bool:
    if difference.only_in != "reference" or UNTYPED.fullmatch(difference.message) is None:
        return False
    body = ast.parse(difference.source.read_bytes()).body
    defined = any(isinstance(node, ast.ClassDef) and node.name == "Any" for node in body)
    return defined and re.search(r":\s*Any\b", source_line(difference)) is not None


def subscripted(node: ast.AST) -> str:
    return node.value.id if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) else ""


@cache
def generic_argument_lines(source: Path) -> set[int]:
    nodes = list(ast.walk(ast.parse(source.read_bytes())))
    assigned = [(node.name, node.value) for node in nodes if isinstance(node, ast.TypeAlias)]
    assigned += [(target, node.value) for node in nodes if isinstance(node, ast.Assign) for target in node.targets]
    aliases = {
        target.id for target, value in assigned if isinstance(target, ast.Name) and subscripted(value) in SEQUENCE_TYPES
    }
    return {
        node.lineno
        for node in nodes
        if subscripted(node) in aliases.union(SEQUENCE_TYPES)
        and any(subscripted(member) in aliases for member in ast.walk(node.slice))
    }


def generic_alias_argument(difference: Difference) -> bool:
    if difference.only_in != "seedbed" or not difference.message.startswith(NESTED_TYPE):
        return False
    return difference.line in generic_argument_lines(difference.source)


def hidden_alias(difference: Difference) -> bool:
    if difference.only_in != "reference" or not difference.message.startswith(NESTED_TYPE):
        return False
    nodes = list(ast.walk(ast.parse(difference.source.read_bytes())))
    aliases = {
        node.name.id
        for node in nodes
        if isinstance(node, ast.TypeAlias) and subscripted(node.value) in SEQUENCE_TYPES
    }
    return any(
        isinstance(member, ast.Name)
        and member.id in aliases
        and member.id in {parameter.name for parameter in node.type_params}
        for node in nodes
        if isinstance(node, ast.TypeAlias) and node.lineno == difference.line
        for member in ast.walk(node.value)
    )


RENAMED: dict[str, tuple[str, str]] = {
    "no-any": (
        "or write `object` for JSON that is only passed through",
        "or write `dict[str, object]` for unparsed JSON",
    ),
    "process-starts": ("the modules in SPAWNERS", "the modules in owners.processes"),
}


@cache
def reference_module(tree: str, name: str) -> ModuleType:
    sys.dont_write_bytecode = True
    sys.path.append(str(CORPUS / tree))
    return importlib.import_module(name)


LOGGED_WORDS = ("output", "text", "error", "body", "stdout", "stderr")


def wider_reference_names(difference: Difference) -> bool:
    if difference.only_in != "reference":
        return False
    module = reference_module("helmut", "tools.check_log_args")
    wider = module.EXTERNAL
    module.EXTERNAL = LOGGED_WORDS
    try:
        narrowed = module.findings_in(difference.source)
    finally:
        module.EXTERNAL = wider
    return (difference.line, difference.message) not in narrowed


@cache
def sql_strings(source: Path) -> tuple[list[tuple[int, int, str]], set[tuple[int, str]]]:
    module = reference_module("skill/scripts", "seedbed.check_sql_text")
    tree = ast.parse(source.read_bytes())
    pieces = {id(part) for node in ast.walk(tree) if isinstance(node, ast.JoinedStr) for part in node.values}
    whole: list[tuple[int, int, str]] = []
    inner: set[tuple[int, str]] = set()
    for node in ast.walk(tree):
        text = module.text_of(node)
        if text is None or not module.SQL.match(text):
            continue
        message = f"SQL text {text.strip()[:40]!r}"
        if id(node) in pieces:
            inner.add((node.lineno, message))
        else:
            whole.append((node.lineno, node.col_offset, message))
    return whole, inner


def fstring_piece(difference: Difference) -> bool:
    _, inner = sql_strings(difference.source)
    return difference.only_in == "reference" and (difference.line, difference.message) in inner


def later_string_on_the_line(difference: Difference) -> bool:
    whole, _ = sql_strings(difference.source)
    ordered = [message for line, _, message in sorted(whole) if line == difference.line]
    return difference.only_in == "reference" and difference.message in ordered[1:]


LISTENED = re.compile(r"""SQL text ['"]LISTEN\s""")


def listen_statement(difference: Difference) -> bool:
    found = LISTENED.match(difference.message) is not None
    return difference.only_in == "seedbed" and found and "listen" in source_line(difference).lower()


def written_otherwise(difference: Difference, name: str | None) -> bool:
    if name is None:
        return False
    if difference.only_in == "seedbed":
        return unicodedata.normalize("NFKC", name) != name and name in source_line(difference)
    words = re.findall(r"\w+", source_line(difference))
    return any(word != name and unicodedata.normalize("NFKC", word) == name for word in words)


UNUSED = re.compile(r"unused (attribute|class|function|import|method|property|variable) '(.+)'")
UNREACHABLE = re.compile(
    r"unreachable code after '\w+'|unreachable 'else' (?:block|expression)"
    r"|unsatisfiable '\w+' condition|redundant if-condition"
)
NOQA = re.compile(r"# noqa(?::\s?(?P<codes>(?:[A-Z]+[0-9]+(?:[,\s]+)?)+))?", re.IGNORECASE)
NOQA_CODES = {
    "attribute": {"V101"},
    "class": {"V102"},
    "function": {"V103"},
    "import": {"V104", "F401"},
    "method": {"V105"},
    "property": {"V106"},
    "variable": {"V107", "F841"},
}
TYPING_CALLS = {"ForwardRef", "NewType", "ParamSpec", "TypeAliasType", "TypeVar", "TypeVarTuple", "cast"}


def unused_name(difference: Difference) -> str | None:
    found = UNUSED.fullmatch(difference.message)
    return None if found is None else found[2]


def unused_name_as_written(difference: Difference) -> bool:
    return written_otherwise(difference, unused_name(difference))


def unreachable_code(difference: Difference) -> bool:
    return difference.only_in == "reference" and UNREACHABLE.fullmatch(difference.message) is not None


def noqa_comment(difference: Difference) -> bool:
    kind = UNUSED.fullmatch(difference.message)
    comment = NOQA.search(source_line(difference))
    if difference.only_in != "seedbed" or kind is None or comment is None:
        return False
    codes = {code.strip() for code in (comment["codes"] or "all").split(",")}
    return bool(codes & {"all", *NOQA_CODES[kind[1]]})


def is_all(node: ast.AST) -> bool:
    return isinstance(node, ast.Name) and node.id == "__all__"


def grows_all(node: ast.AST) -> bool:
    if isinstance(node, ast.AugAssign | ast.AnnAssign):
        return is_all(node.target)
    if isinstance(node, ast.Assign):
        return any(map(is_all, node.targets)) and not isinstance(node.value, ast.List | ast.Tuple)
    is_method = isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    return is_method and node.func.attr in {"append", "extend"} and is_all(node.func.value)


def texts(root: ast.AST) -> set[str]:
    constants = (node.value for node in ast.walk(root) if isinstance(node, ast.Constant))
    return {value for value in constants if isinstance(value, str)}


@lru_cache(maxsize=32)
def later_exports(source: Path) -> set[str]:
    nodes = ast.walk(ast.parse(source.read_bytes()))
    return {text for node in nodes if grows_all(node) for text in texts(node)}


def export_added_later(difference: Difference) -> bool:
    return difference.only_in == "reference" and unused_name(difference) in later_exports(difference.source)


def quoted_types(node: ast.AST) -> set[str]:
    if isinstance(node, ast.arg | ast.AnnAssign) and node.annotation is not None:
        return texts(node.annotation)
    if isinstance(node, FUNCTIONS) and node.returns is not None:
        return texts(node.returns)
    if isinstance(node, ast.ClassDef):
        return {text for base in node.bases for text in texts(base)}
    if not isinstance(node, ast.Call):
        return set()
    called = node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, "id", None)
    if called == "cast":
        return {text for argument in node.args[:1] for text in texts(argument)}
    return texts(node) if called in TYPING_CALLS else set()


@lru_cache(maxsize=32)
def names_in_quoted_types(source: Path) -> set[str]:
    nodes = ast.walk(ast.parse(source.read_bytes()))
    return {name for node in nodes for text in quoted_types(node) for name in re.findall(r"\w+", text)}


def quoted_type(difference: Difference) -> bool:
    return difference.only_in == "reference" and unused_name(difference) in names_in_quoted_types(difference.source)


ONE_STATEMENT = re.compile(r"'(\S+)' is one statement")
TOO_SHORT = re.compile(r"(private|nested) '(\S+)' has \d+ statement.*")
COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
SCOPES = (*FUNCTIONS, ast.ClassDef, ast.Lambda, *COMPREHENSIONS)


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


CHAIN = re.compile(r"(\S+) -> (\S+) -> (\S+): inline \3 into \2")
Function = ast.FunctionDef | ast.AsyncFunctionDef


@dataclass(frozen=True)
class Chain:
    functions: dict[str, Function]
    first: str
    second: str
    third: str

    def pair(self) -> list[Function]:
        return [self.functions[self.second], self.functions[self.third]]


@cache
def module_functions(source: Path) -> dict[str, Function]:
    return {node.name: node for node in ast.parse(source.read_bytes()).body if isinstance(node, FUNCTIONS)}


def called_names(node: ast.AST) -> list[str]:
    calls = [call.func for call in ast.walk(node) if isinstance(call, ast.Call)]
    return [callee.id for callee in calls if isinstance(callee, ast.Name)]


def chain(difference: Difference) -> Chain | None:
    message = CHAIN.fullmatch(difference.message)
    if message is None:
        return None
    found = Chain(module_functions(difference.source), message[1], message[2], message[3])
    calls = [node for node in ast.walk(found.functions[found.second]) if isinstance(node, ast.Call)]
    at_line = [call.func for call in calls if call.lineno == difference.line]
    is_there = any(isinstance(callee, ast.Name) and callee.id == found.third for callee in at_line)
    return found if is_there and found.second in called_names(found.functions[found.first]) else None


@cache
def reference_complexity() -> ModuleType:
    sys.path.append(str(CORPUS / "sisif"))
    return importlib.import_module("scripts.check.check_cognitive_complexity")


@cache
def callers(source: Path) -> dict[str, str]:
    functions = module_functions(source)
    calls = [(name, caller) for caller, node in functions.items() for name in called_names(node) if name in functions]
    names = [name for name, _ in calls]
    return {name: caller for name, caller in calls if names.count(name) == 1}


def entry_point(name: str, above: dict[str, str]) -> str:
    seen: set[str] = set()
    while name in above and name not in seen:
        seen.add(name)
        name = above[name]
    return name


def complexity_of_the_whole_chain(difference: Difference) -> bool:
    found = chain(difference)
    if difference.only_in != "seedbed" or found is None:
        return False
    score_of = reference_complexity().score_of
    above = callers(difference.source)
    entry = entry_point(found.third, above)
    group = [node for name, node in found.functions.items() if entry_point(name, above) == entry]
    return sum(map(score_of, found.pair())) <= 15 < sum(map(score_of, group))


def own_statements(function: Function) -> list[ast.AST]:
    nodes: list[ast.AST] = []
    waiting: list[ast.AST] = [*function.body]
    while waiting:
        node = waiting.pop()
        nodes.append(node)
        inner = ast.iter_child_nodes(node)
        waiting.extend(child for child in inner if not isinstance(child, (*DEFINITIONS, ast.Lambda)))
    return [node for node in nodes if isinstance(node, (ast.stmt, ast.ExceptHandler, ast.match_case))]


def statements_ruff_leaves_out(difference: Difference) -> bool:
    found = chain(difference)
    if difference.only_in != "seedbed" or found is None:
        return False
    nodes = [node for function in found.pair() for node in own_statements(function)]
    left_out = sum(isinstance(node, (ast.Return, ast.For, ast.AsyncFor)) for node in nodes)
    return len(nodes) - 1 > 15 >= len(nodes) - 1 - left_out


def names_of_a_nested_definition(difference: Difference) -> bool:
    found = chain(difference)
    if difference.only_in != "seedbed" or found is None:
        return False
    bodies = [function.body for function in found.pair()]
    own = [stored([statement for statement in body if not isinstance(statement, CLOSED)]) for body in bodies]
    inner = [stored([statement for statement in body if isinstance(statement, DEFINITIONS)]) for body in bodies]
    entered = [names | below for names, below in zip(own, inner, strict=True)]
    return sum(map(len, own)) <= 8 < sum(map(len, entered))


@cache
def used_through_a_module(tree: Path) -> set[tuple[str, str]]:
    found: set[tuple[str, str]] = set()
    for source in tree.rglob("*.py"):
        try:
            file = scoped(source)
        except (SyntaxError, ValueError, RecursionError):
            continue
        found |= {
            (node.value.id, node.attr)
            for node in file.parents
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id in file.imported
        }
    return found


def use_outside_the_import_root(difference: Difference) -> bool:
    found = chain(difference)
    if difference.only_in != "reference" or found is None:
        return False
    used = used_through_a_module(tree_of(difference))
    return any((module_stem(difference), name) in used for name in (found.second, found.third))


CLASS = re.compile(r"class (\S+) (?:(is not a dataclass), exception, shape or framework subclass|declares behavior, .*)")


@dataclass(frozen=True)
class Origins:
    top_level: frozenset[str]
    inside: frozenset[str]
    has_inside_star: bool


@lru_cache(maxsize=32)
def classes(source: Path) -> list[ast.ClassDef]:
    return [node for node in ast.walk(ast.parse(source.read_bytes())) if isinstance(node, ast.ClassDef)]


def reported_class(difference: Difference) -> ast.ClassDef | None:
    found = CLASS.fullmatch(difference.message)
    if found is None:
        return None
    for node in classes(difference.source):
        lines = {node.lineno} if found[2] else {statement.lineno for statement in node.body}
        if node.name == found[1] and difference.line in lines:
            return node
    return None


def head(node: ast.expr) -> str:
    while isinstance(node, ast.Attribute | ast.Subscript | ast.Call):
        node = node.func if isinstance(node, ast.Call) else node.value
    return node.id if isinstance(node, ast.Name) else ""


def family(difference: Difference) -> list[ast.ClassDef]:
    reported = reported_class(difference)
    found = [] if reported is None else [reported]
    for node in found:
        heads = {head(base) for base in node.bases}
        found += [one for one in classes(difference.source) if one.name in heads and one not in found]
    return found


@lru_cache(maxsize=32)
def origins(source: Path, path: str) -> Origins:
    package = Path(path).parent
    root = source.parents[len(Path(path).parts) - 1]
    folders = [root / folder for folder in (package, *package.parents, "src")]
    top_level: set[str] = set()
    inside: set[str] = set()
    tree = ast.parse(source.read_bytes())
    for node in ast.walk(tree):
        if not isinstance(node, ast.Import | ast.ImportFrom):
            continue
        for alias in node.names:
            module = Path(*((node.module or "") if isinstance(node, ast.ImportFrom) else alias.name).split("."))
            name = alias.asname or alias.name.partition(".")[0]
            if node in tree.body:
                top_level.add(name)
            files = [folder / file for folder in folders for file in (f"{module}.py", module / "__init__.py")]
            if any(file.is_file() for file in files):
                inside.add(name)
    return Origins(frozenset(top_level), frozenset(inside), "*" in inside)


def knows_more(difference: Difference) -> bool:
    found = CLASS.fullmatch(difference.message)
    return found is not None and difference.only_in == ("reference" if found[2] else "seedbed")


def base_in_another_module(difference: Difference) -> bool:
    if not knows_more(difference):
        return False
    inside = origins(difference.source, difference.path).inside
    return any(head(base) in inside for node in family(difference) for base in node.bases)


def second_kind_from_a_star_import(difference: Difference) -> bool:
    found = CLASS.fullmatch(difference.message)
    node = reported_class(difference)
    if found is None or node is None or knows_more(difference):
        return False
    known = origins(difference.source, difference.path)
    bound = known.top_level | {one.name for one in classes(difference.source)} | set(dir(builtins))
    heads = {head(one) for one in node.decorator_list}
    return known.has_inside_star and bool(node.bases) and bool(heads - bound)


def name_from_a_star_import(difference: Difference) -> bool:
    if not knows_more(difference):
        return second_kind_from_a_star_import(difference)
    known = origins(difference.source, difference.path)
    bound = known.top_level | {node.name for node in classes(difference.source)} | set(dir(builtins))
    heads = {head(one) for node in family(difference) for one in (*node.bases, *node.decorator_list)}
    return known.has_inside_star and bool(heads - bound)


def uncalled_not_implemented(difference: Difference) -> bool:
    found = CLASS.fullmatch(difference.message)
    if difference.only_in != "reference" or found is None or found[2]:
        return False
    node = reported_class(difference)
    for statement in [] if node is None else node.body:
        if statement.lineno == difference.line and isinstance(statement, FUNCTIONS):
            body = statement.body[1:] if ast.get_docstring(statement) is not None else statement.body
            match body:
                case [ast.Raise(exc=ast.Name(id="NotImplementedError"))]:
                    return True
    return False


LISTED_IN = {
    "argparse.py": {"Action"},
    "enum.py": {"Enum", "Flag"},
    "logging/__init__.py": {"Handler", "Logger", "StreamHandler"},
    "typing.py": {"Protocol"},
    "unittest/case.py": {"TestCase"},
}


def library_that_is_listed(difference: Difference) -> bool:
    listed = LISTED_IN.get(difference.path, set())
    defined = {node.name for node in classes(difference.source)}
    return any(head(base) in listed & defined for node in family(difference) for base in node.bases)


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
    "classes": {
        "base-in-another-module": base_in_another_module,
        "library-that-is-listed": library_that_is_listed,
        "name-from-a-star-import": name_from_a_star_import,
        "uncalled-not-implemented": uncalled_not_implemented,
    },
    "function-size": {"names-of-a-nested-definition": direct_definition_names},
    "indirection": {
        "complexity-of-the-whole-chain": complexity_of_the_whole_chain,
        "names-of-a-nested-definition": names_of_a_nested_definition,
        "statements-ruff-leaves-out": statements_ruff_leaves_out,
        "use-outside-the-import-root": use_outside_the_import_root,
    },
    "log-arguments": {"wider-reference-names": wider_reference_names},
    "names": {"name-as-written": name_as_written, "parameter-line": parameter_line},
    "nested-sequences": {
        "generic-alias-argument": generic_alias_argument,
        "type-parameter-named-as-an-alias": hidden_alias,
    },
    "no-coercion": {"keyword-arguments": keyword_arguments, "own-any": own_any},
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
    "sql-text": {
        "f-string-piece": fstring_piece,
        "later-string-on-the-line": later_string_on_the_line,
        "listen-statement": listen_statement,
    },
    "untyped-collections": {"any-in-signature": any_mention},
    "unused": {
        "export-added-later": export_added_later,
        "name-as-written": unused_name_as_written,
        "noqa-comment": noqa_comment,
        "quoted-type": quoted_type,
        "unreachable-code": unreachable_code,
    },
}
