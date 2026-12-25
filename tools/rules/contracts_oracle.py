from __future__ import annotations

import json
import sys

import grimp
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


def chains(metadata: dict) -> list[dict]:
    return [
        {"pair": [found["downstream_module"], found["upstream_module"]], "edges": [[step["importer"], step["imported"]] for step in chain]}
        for found in metadata.get("invalid_chains", [])
        for chain in found.get("chains", [])
    ]


def imports(roots: list[str]) -> list[tuple[str, str]]:
    graph = grimp.build_graph(*roots, include_external_packages=True, cache_dir=None)
    return [(importer, imported) for importer in sorted(graph.modules) for imported in sorted(graph.find_modules_directly_imported_by(importer))]


def answer(contract: dict, roots: list[str]) -> dict:
    asked = options(contract, roots)
    use_cases._register_contract_types(asked)
    try:
        report = use_cases.create_report(asked, cache_dir=None)
        if report.could_not_run:
            return {"verdict": "error", "edges": [], "chains": [], "detail": str(report)}
        ((_, check),) = report.get_contracts_and_checks()
    except Exception as error:
        return {"verdict": "error", "edges": [], "chains": [], "detail": str(error)}
    verdict = "kept" if check.kept else "broken"
    found = chains(check.metadata) if contract["type"] == "forbidden" else []
    return {"verdict": verdict, "edges": sorted(links(check.metadata)), "chains": found, "detail": ""}


def main() -> int:
    asked = json.load(sys.stdin)
    sys.path[:0] = asked["paths"]
    configure()
    answers = [answer(contract, asked["roots"]) for contract in asked["contracts"]]
    print(json.dumps({"imports": imports(asked["roots"]), "answers": answers}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
