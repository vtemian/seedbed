from __future__ import annotations

import json
import sys

from importlinter.application import use_cases
from importlinter.application.user_options import UserOptions
from importlinter.configuration import configure


def options(contract: dict, roots: list[str]) -> UserOptions:
    values = {key: str(item) if isinstance(item, bool) else item for key, item in contract.items()}
    session = {"root_packages": roots, "include_external_packages": "True"}
    return UserOptions(session_options=session, contracts_options=[values])


def links(found: object) -> set[tuple[str, str]]:
    if isinstance(found, dict):
        if "importer" in found and "imported" in found and "line_numbers" in found:
            return {(found["importer"], found["imported"])}
        return set().union(*(links(item) for item in found.values()))
    if isinstance(found, list):
        return set().union(*(links(item) for item in found))
    return set()


def answer(contract: dict, roots: list[str]) -> dict:
    asked = options(contract, roots)
    use_cases._register_contract_types(asked)
    try:
        report = use_cases.create_report(asked, cache_dir=None)
        if report.could_not_run:
            return {"verdict": "error", "edges": [], "detail": str(report)}
        ((_, check),) = report.get_contracts_and_checks()
    except Exception as error:
        return {"verdict": "error", "edges": [], "detail": str(error)}
    verdict = "kept" if check.kept else "broken"
    return {"verdict": verdict, "edges": sorted(links(check.metadata)), "detail": ""}


def main() -> int:
    asked = json.load(sys.stdin)
    sys.path[:0] = asked["paths"]
    configure()
    print(json.dumps([answer(contract, asked["roots"]) for contract in asked["contracts"]]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
