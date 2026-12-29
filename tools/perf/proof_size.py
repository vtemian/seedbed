import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GROUPS = {
    "Rust": {
        "program": r"crates/seedbed_python/src/.*\.rs",
        "specification": r"lean/Spec/(?!(?:CSS|PHP|Rust|TypeScript)(?:/|\.lean$)).*\.lean",
        "proofs": r"lean/Proofs/(?!(?:CSS|PHP|Rust|TypeScript)(?:/|\.lean$)).*\.lean",
        "generated model": r"lean/SeedbedPython/.*\.lean",
    },
    "Rattle": {
        "program and contracts": r"rattle/python/src/.*\.rt",
        "specification": r"rattle/python/specs/.*\.antt",
        "proofs": r"rattle/python/proofs/.*\.antt",
        "proofs linked to the extracted model": r"rattle/python/(linked|reference)/.*",
        "proof generators": r"tools/(native|port|link|gen_parser)_.*\.py",
    },
}


def count(paths: list[str], pattern: str, root: Path = ROOT) -> tuple[int, int]:
    chosen = [path for path in paths if re.fullmatch(pattern, path)]
    if not chosen:
        raise SystemExit(f"no tracked files match {pattern}")
    return len(chosen), sum((root / path).read_bytes().count(b"\n") for path in chosen)


def main() -> None:
    listing = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, text=True, check=True)
    paths = listing.stdout.split("\0")
    for side, groups in GROUPS.items():
        for name, pattern in groups.items():
            files, lines = count(paths, pattern)
            print(f"{side:<8}{name:<38}{files:>6} files{lines:>9} lines")


if __name__ == "__main__":
    main()
