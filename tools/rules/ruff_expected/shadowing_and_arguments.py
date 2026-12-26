from __future__ import annotations

import ast

from ruff_difference import Difference, Predicate
from ruff_scopes import called_name, own_nodes, read


def locals_in_a_lambda_of_a_class(difference: Difference) -> bool:
    module = read(difference)
    if difference.only_in != "ruff" or module is None:
        return False
    innermost, *outer = module.scopes_at((difference.line, difference.column))
    if not isinstance(innermost, ast.Lambda) or not any(isinstance(scope, ast.ClassDef) for scope in outer):
        return False
    return any(isinstance(node, ast.Call) and called_name(node.func) == "locals" for node in own_nodes(innermost))


EXPECTED: dict[str, dict[str, Predicate]] = {
    "unused-lambda-argument": {
        "locals-in-a-lambda-of-a-class": locals_in_a_lambda_of_a_class,
    },
}
