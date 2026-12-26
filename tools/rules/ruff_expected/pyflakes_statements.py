from __future__ import annotations

import ast

from ruff_difference import Difference, Predicate, reported_twice
from ruff_scopes import read


def twice_in_a_stub_base(difference: Difference) -> bool:
    module = read(difference)
    if not reported_twice(difference) or difference.source.suffix != ".pyi" or module is None:
        return False
    place = (difference.line, difference.column)
    return any(
        module.start(value) <= place < module.end(value)
        for node in ast.walk(module.tree)
        if isinstance(node, ast.ClassDef)
        for value in [*node.bases, *(keyword.value for keyword in node.keywords)]
    )


EXPECTED: dict[str, dict[str, Predicate]] = {
    "yield-outside-function": {"twice-in-the-base-of-a-stub": twice_in_a_stub_base},
}
