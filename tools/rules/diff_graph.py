from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from corpus import ROOT, Pinned, export, projects

ORACLE = ROOT / ".tools" / "rules-venv" / "bin" / "python"
LISTING = ROOT / "target" / "debug" / "examples" / "imports"
PACKAGES = {"kos": "backend", "helmut": "backend"}
SOURCE = "src"
GRIMP = """
import sys
import grimp

sys.path.insert(0, sys.argv[1])
graph = grimp.build_graph(sys.argv[2], cache_dir=None)
for module in sorted(graph.modules):
    print("module", module, sep="\\t")
    for imported in sorted(graph.find_modules_directly_imported_by(module)):
        print("import", module, imported, sep="\\t")
"""


def rows(command: list[str | Path], folder: Path) -> set[tuple[str, ...]]:
    path = os.pathsep.join([str(ORACLE.parent), os.environ["PATH"]])
    run = subprocess.run(command, cwd=folder, env=os.environ | {"PATH": path}, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(f"{command[0]} failed in {folder}:\n{run.stderr}")
    return {tuple(line.split("\t")) for line in run.stdout.splitlines()}


def belongs(row: tuple[str, ...], package: str) -> bool:
    return all(name == package or name.startswith(f"{package}.") for name in row[1:])


def outside_packages(found: set[tuple[str, ...]], package: str) -> set[str]:
    modules = {row[1] for row in found if row[0] == "module"}
    outside: set[str] = set()
    for module in sorted(modules - {package}):
        parent = module.rpartition(".")[0]
        if parent not in modules or parent in outside:
            outside.add(module)
    return outside


def differs(row: Pinned, package: str) -> bool:
    folder = export(row)
    ours = {found for found in rows([LISTING, folder], folder) if belongs(found, package)}
    outside = outside_packages(ours, package)
    ours = {found for found in ours if outside.isdisjoint(found[1:])}
    for module in sorted(outside):
        print(f"{row.name}: not compared, grimp skips a folder without __init__.py: {module}")
    theirs = rows([ORACLE, "-I", "-c", GRIMP, folder / SOURCE, package], folder)
    for found in sorted(ours - theirs):
        print(f"{row.name}: only seedbed: {' '.join(found)}")
    for found in sorted(theirs - ours):
        print(f"{row.name}: only grimp: {' '.join(found)}")
    counts = [sum(found[0] == kind for found in side) for kind in ("module", "import") for side in (ours, theirs)]
    print("{}: modules {} seedbed, {} grimp; edges {} seedbed, {} grimp".format(row.name, *counts))
    return ours != theirs or not all(counts)


def main() -> int:
    if not ORACLE.is_file():
        raise SystemExit("no .tools/rules-venv: run `make rules-tools`")
    pinned = {row.name: row for row in projects()}
    return int(any([differs(pinned[name], package) for name, package in PACKAGES.items()]))


if __name__ == "__main__":
    sys.exit(main())
