from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "lean"


def is_builtin(name: str, root: Path, lib: Path) -> bool:
    parts = name.split(".")
    if parts[0] not in {"Init", "Std", "Lean"}:
        return False
    module = Path(*parts)
    if (root / module.with_suffix(".lean")).exists():
        return False
    return (lib / module.with_suffix(".olean")).is_file()


def check_imports(root: Path, language: str = "TypeScript") -> list[str]:
    spec = root / "Spec" / language
    files = sorted(spec.rglob("*.lean"))
    if spec.with_suffix(".lean").is_file():
        files.append(spec.with_suffix(".lean"))
    if not files:
        return [f"No Lean modules found for Spec.{language}"]

    shared = root / "Spec" / "Lexical" / "SourceCharacter.lean"
    if language in {"TypeScript", "Rust"} and shared.is_file():
        files.append(shared)
    modules = {".".join(path.relative_to(root).with_suffix("").parts) for path in files}
    lib = Path(subprocess.check_output(["lean", "--print-libdir"], cwd=LEAN, text=True).strip())
    paths = "".join(f"{path.absolute()}\n" for path in files)
    output = subprocess.check_output(["lean", "--deps-json", "--stdin"], input=paths, cwd=LEAN, text=True)
    findings = []
    for path, report in zip(files, json.loads(output)["imports"], strict=True):
        if report["errors"] or "result" not in report:
            findings.extend(report["errors"] or [f"{path}: missing Lean import header"])
            continue
        names = {item["module"] for item in report["result"]["imports"]}
        allowed = set() if path == shared else modules
        for name in sorted(names - allowed):
            if not is_builtin(name, root, lib):
                findings.append(f"{path.relative_to(root)}: forbidden {language} spec import {name}")
    return findings


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--language", choices=("TypeScript", "Rust", "PHP"), default="TypeScript")
    errors = check_imports(LEAN, parser.parse_args().language)
    for error in errors:
        print(error, file=sys.stderr)
    sys.exit(1 if errors else 0)
