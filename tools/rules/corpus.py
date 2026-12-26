from __future__ import annotations

import csv
import hashlib
import os
import re
import shutil
import subprocess
import sys
import sysconfig
import tarfile
from dataclasses import dataclass
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CORPUS = ROOT / "target" / "rules-corpus"
PROJECTS = HERE / "projects"
STDLIB = "stdlib"
STDLIB_CONFIG = '[tool.seedbed]\nsource = ["."]\n\n[project]\nrequires-python = ">=3.14"\n'
PYTHON = (".py", ".pyi")
SNIFFED = 8000
RELEASE = re.compile(r'#define PY_VERSION\s+"([^"]+)"')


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
        process.stdout.read()
    if process.returncode:
        raise SystemExit(f"{row.name}: git archive of {row.treeish} in {row.repository} failed")


def digest(folder: Path) -> str:
    total = hashlib.sha256()
    for path in sorted(folder.rglob("*")):
        linked = path.is_symlink()
        if linked or not path.is_dir():
            content = os.fsencode(path.readlink()) if linked else path.read_bytes()
            total.update(f"{path.relative_to(folder).as_posix()}\0{linked}\0".encode())
            total.update(hashlib.sha256(content).digest())
    return total.hexdigest()


@cache
def export(row: Pinned) -> Path:
    folder = CORPUS / row.name
    stamp = CORPUS / f"{row.name}.stamp"
    exporter = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    wanted = f"{exporter}\n{row.treeish}\n{row.config}"
    if folder.is_dir() and stamp.is_file() and stamp.read_text() == f"{wanted}\n{digest(folder)}":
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
    stamp.write_text(f"{wanted}\n{digest(folder)}")
    return folder


@dataclass(frozen=True)
class Library:
    source: Path
    version: str
    root: Path
    files: list[str]


def unlistable(error: OSError) -> None:
    raise error


def library_files(source: Path) -> list[str]:
    found: list[str] = []
    for folder, inner, names in os.walk(source, onerror=unlistable):
        inner[:] = [name for name in inner if name != "site-packages"]
        found += [(Path(folder) / name).relative_to(source).as_posix() for name in names if name.endswith(PYTHON)]
    return sorted(found)


def library_version(source: Path) -> str:
    header = source.parent.parent / "include" / source.name / "patchlevel.h"
    found = RELEASE.search(header.read_text()) if header.is_file() else None
    return found.group(1) if found else "unknown"


def standard_library() -> Library:
    source = Path(os.environ.get("SEEDBED_STDLIB") or sysconfig.get_path("stdlib")).resolve()
    if not source.is_dir():
        raise SystemExit(f"SEEDBED_STDLIB: {source} is not a folder")
    files = library_files(source)
    if not files:
        raise SystemExit(f"SEEDBED_STDLIB: {source} holds no .py or .pyi file outside site-packages")
    folder = CORPUS / STDLIB
    shutil.rmtree(folder, ignore_errors=True)
    for inside in files:
        (folder / inside).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / inside, folder / inside)
    (folder / "pyproject.toml").write_text(STDLIB_CONFIG)
    return Library(source, library_version(source), folder, files)


def projects() -> list[Pinned]:
    return [row for row in pinned() if row.config]


def main() -> int:
    for row in pinned():
        print(f"{row.name}: {row.commit} in {export(row)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
