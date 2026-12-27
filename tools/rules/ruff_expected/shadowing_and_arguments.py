from __future__ import annotations

import ast

from ruff_difference import Difference, Predicate
from ruff_scopes import own_nodes, read


def is_locals_call(node: ast.AST) -> bool:
    return isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "locals"


def locals_in_a_lambda_of_a_class(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "ruff" or module is None:
        return False
    innermost, *outer = module.scopes_at((difference.line, difference.column))
    if not isinstance(innermost, ast.Lambda) or not any(isinstance(scope, ast.ClassDef) for scope in outer):
        return False
    return any(is_locals_call(node) for node in own_nodes(innermost))


EXPECTED: dict[str, dict[str, Predicate]] = {
    "unused-lambda-argument": {
        "locals-in-a-lambda-of-a-class": locals_in_a_lambda_of_a_class,
    },
}
