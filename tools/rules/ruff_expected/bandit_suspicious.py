from __future__ import annotations

from ruff_difference import Difference, Predicate, in_a_stub_package


def stub_package(difference: Difference) -> bool:
    return difference.only_in == "seedbed" and in_a_stub_package(difference)


STUB_PACKAGE: dict[str, Predicate] = {"stub-package": stub_package}

EXPECTED: dict[str, dict[str, Predicate]] = {
    "suspicious-xml-element-tree-usage": STUB_PACKAGE,
    "suspicious-xml-expat-reader-usage": STUB_PACKAGE,
}
