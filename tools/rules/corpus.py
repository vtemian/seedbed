from __future__ import annotations

import csv
import os
import shutil
import subprocess
import sys
import sysconfig
import tarfile
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CORPUS = ROOT / "target" / "rules-corpus"
PROJECTS = HERE / "projects"
STDLIB = "stdlib"
STDLIB_CONFIG = '[tool.seedbed]\nsource = ["."]\n'
PYTHON = (".py", ".pyi")
SNIFFED = 8000


@dataclass(frozen=True)
class Pinned:
    name: str
    repository: Path
    commit: str
    folder: str

    @property
    def treeish(self) -> str:
        return self.commit if self.folder == "." else f"{self.commit}:{self.folder}"

    @property
    def config(self) -> str:
        path = PROJECTS / f"{self.name}.toml"
        return path.read_text() if path.is_file() else ""


def pinned() -> list[Pinned]:
    with (HERE / "corpus.tsv").open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    return [Pinned(row["name"], Path(row["repository"]).expanduser(), row["commit"], row["folder"]) for row in rows]


def git(row: Pinned, *arguments: str) -> list[str]:
    return ["git", "-C", str(row.repository), *arguments]


def tracked(row: Pinned) -> list[str]:
    listed = subprocess.run(git(row, "ls-tree", "-r", "-z", "--name-only", row.treeish), capture_output=True, check=True)
    return sorted(name for name in listed.stdout.decode().split("\0") if name.endswith(PYTHON))


def kept(name: str, content: bytes) -> bytes:
    is_binary = b"\0" in content[:SNIFFED] and not name.endswith(PYTHON)
    return b"" if is_binary else content


def extract(row: Pinned, folder: Path) -> None:
    with subprocess.Popen(git(row, "archive", "--format=tar", row.treeish), stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for member in archive:
                source = archive.extractfile(member) if member.isfile() else None
                if source is None:
                    continue
                path = folder / member.name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(kept(member.name, source.read()))
    if process.returncode:
        raise SystemExit(f"{row.name}: git archive of {row.treeish} in {row.repository} failed")


def export(row: Pinned) -> Path:
    folder = CORPUS / row.name
    stamp = CORPUS / f"{row.name}.stamp"
    wanted = f"{row.treeish}\n{row.config}"
    if folder.is_dir() and stamp.is_file() and stamp.read_text() == wanted:
        return folder
    if not row.repository.is_dir():
        raise SystemExit(f"{row.name}: no repository at {row.repository}")
    stamp.unlink(missing_ok=True)
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    extract(row, folder)
    if row.config:
        with (folder / "pyproject.toml").open("a") as file:
            file.write(f"\n{row.config}")
    stamp.write_text(wanted)
    return folder


def standard_library() -> Path:
    source = Path(os.environ.get("SEEDBED_STDLIB") or sysconfig.get_path("stdlib"))
    folder = CORPUS / STDLIB
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    for path in source.rglob("*.py"):
        inside = path.relative_to(source)
        if "site-packages" not in inside.parts:
            (folder / inside).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, folder / inside)
    (folder / "pyproject.toml").write_text(STDLIB_CONFIG)
    return folder


def projects() -> list[Pinned]:
    return [row for row in pinned() if row.config]


def main() -> int:
    for row in pinned():
        print(f"{row.name}: {row.commit} in {export(row)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
