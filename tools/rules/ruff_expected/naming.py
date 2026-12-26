from __future__ import annotations

from ruff_difference import Difference, Predicate, in_a_stub_package


def stub_package(difference: Difference) -> bool:
    return difference.only_in == "ruff" and in_a_stub_package(difference)


EXPECTED: dict[str, dict[str, Predicate]] = {"invalid-function-name": {"stub-package": stub_package}}
