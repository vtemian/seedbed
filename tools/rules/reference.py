from __future__ import annotations

import ast
import importlib
import json
import re
import sys
import tomllib
from pathlib import Path
from types import ModuleType

ROW = re.compile(r"(.+?):(\d+): (.*)", re.DOTALL)


def readable(path: Path) -> bool:
    if path.suffix not in (".py", ".pyi"):
        return True
    try:
        ast.parse(path.read_text())
    except (SyntaxError, ValueError, RecursionError):
        return False
    return True


def parsed(root: Path, row: str) -> tuple[str, int, str]:
    found = ROW.fullmatch(row)
    if found is None:
        raise SystemExit(f"the reference printed a row without a path and a line: {row}")
    path = Path(found.group(1))
    inside = path.relative_to(root) if path.is_absolute() else path
    return inside.as_posix(), int(found.group(2)), found.group(3)


def unparsable_as_nameless(module: ModuleType) -> None:
    names_in = module.names_in

    def guarded(annotation: ast.expr) -> list[str]:
        try:
            return names_in(annotation)
        except SyntaxError:
            return []

    module.names_in = guarded


CRASHES = {"tools.check_untyped_records": unparsable_as_nameless}
ROOTED = ("scripts.check.check_indirection", "scripts.check.check_one_liners", "scripts.check.check_short_funcs")


def import_root(tree: Path) -> Path:
    config = tree / "pyproject.toml"
    if not config.is_file():
        return tree
    folder = tree / tomllib.loads(config.read_text())["tool"]["seedbed"]["source"][0]
    while folder != tree and (folder / "__init__.py").is_file():
        folder = folder.parent
    return folder if (folder / "__init__.py").is_file() or folder.name == "src" else tree


def rooted(tree: Path) -> None:
    sys.modules["scripts.check.findings"].ROOT = tree
    sys.modules["scripts.check.modules"].ROOT = import_root(tree)


def rows(tree: Path, name: str, files: list[str]) -> list[str]:
    module = importlib.import_module(name)
    kept: list[str] = []

    def keep(_name: str, bad: list[str], _advice: str) -> int:
        kept.extend(bad)
        return 0

    module.findings.report = keep
    if name in CRASHES:
        CRASHES[name](module)
    if name in ROOTED:
        rooted(tree)
    if files:
        module.main(files)
    return kept


def main() -> int:
    scripts, name, tree = sys.argv[1:]
    root = Path(tree)
    listed = [root / line for line in sys.stdin.read().splitlines()]
    read = [path for path in listed if readable(path)]
    sys.path.insert(0, scripts)
    found = [parsed(root, row) for row in rows(root, name, [str(path) for path in read])]
    unread = [path.relative_to(root).as_posix() for path in set(listed) - set(read)]
    print(json.dumps({"rows": found, "unread": sorted(unread)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
