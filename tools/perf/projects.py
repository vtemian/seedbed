import argparse
import hashlib
import json
import os
import resource
import statistics
import subprocess
import tarfile
import tempfile
import urllib.request
from pathlib import Path

PROJECTS = {
    "django": ("django/django", "bc833e8883db4a333a6485d91637b78c85e2b13b",
               "7692c95bd24a2fda3bbf1b2c2783e25ba803580b3a272d7a06759c53c0c6f1cd"),
    "pandas": ("pandas-dev/pandas", "9c8bc3e55188c8aff37207a74f1dd144980b8874",
               "b7ed8b496d588c54a856145190be3af7079c9baa83a8510b793fe5451fd83ccb"),
    "sympy": ("sympy/sympy", "fe935ceb303891d1f8bea4c03b19fd9ec9464b02",
              "2523a47b0c12221f64f4256746843f4feeaf6b3bb68fc3d0b13b197b2580b4b8"),
    "pytorch": ("pytorch/pytorch", "0fabc3ba44823f257e70ce397d989c8de5e362c1",
                "9f232ae28cae36bf21276b18b916422afa087cfaa98546f5139fdfa7ef0f91fc"),
    "homeassistant": ("home-assistant/core", "9a29cc53efb842b4c6f7a066ee2dd412fc56e1aa",
                      "05dde48d85cd1614ac2ec4e781b10c3b12382b494fbb8bb3ec3902c6b79a404e"),
}
REJECT = "tests/test_runner_apps/tagged/tests_syntax_error.py"


def inventory(root, expected):
    digest = hashlib.sha256()
    paths = sorted(root.rglob("*.py"))
    for path in paths:
        name = str(path.relative_to(root))
        if path.is_symlink() or any(char in str(path) for char in "\t\n\r"):
            raise ValueError(f"invalid input path {path!r}")
        digest.update(name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    if not paths or digest.hexdigest() != expected:
        raise ValueError(f"unexpected Python inputs under {root}")
    return paths


def prepare(root, project):
    repo, commit, digest = PROJECTS[project]
    folder = root / project
    if not folder.exists():
        url = f"https://codeload.github.com/{repo}/tar.gz/{commit}"
        with tempfile.TemporaryDirectory(dir=root) as work:
            scratch = Path(work) / project
            with urllib.request.urlopen(url, timeout=180) as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
                for entry in tar:
                    if entry.isfile() and entry.name.endswith(".py"):
                        path = scratch / Path(entry.name).relative_to(f"{repo.split('/')[1]}-{commit}")
                        if ".." in path.parts:
                            raise ValueError(entry.name)
                        path.parent.mkdir(parents=True, exist_ok=True)
                        with path.open("xb") as output:
                            output.write(tar.extractfile(entry).read())
            inventory(scratch, digest)
            scratch.rename(folder)
    return inventory(folder, digest)


def run(binary, paths, refusals, size, *, compact=False):
    listing = "".join(f"{path}\n" for path in paths)
    command = [binary, "--compact"] if compact else [binary]
    output = subprocess.check_output(command, input=listing, text=True, timeout=180)
    *rejected, totals, peak = output.splitlines()
    if rejected != [f"reject\t{path}" for path in refusals]:
        raise ValueError(f"{binary} unexpected rejections {rejected!r}")
    label, files, count, tokens, ns = totals.split("\t")
    key, kib, unit = peak.split()
    if (label, int(files), int(count)) != ("result", len(paths) - len(refusals), size):
        raise ValueError(f"{binary} wrong workload {totals}")
    if (key, unit) != ("VmHWM:", "kB") or min(int(tokens), int(ns), int(kib)) <= 0:
        raise ValueError(f"{binary} incomplete measurement")
    return int(tokens), int(ns), int(kib)


def child_seconds():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


ORDERS = ("path", "reverse", "size", "smallest", "alternating", "shuffle")


def ordered(paths, order, seed=0):
    """Use ranks in the sorted inventory, independent of the checkout path."""
    if order == "path":
        return paths
    if order == "reverse":
        return paths[::-1]
    if order == "shuffle":
        # Hash path ranks so different checkouts and Python versions agree.
        ranks = sorted(range(len(paths)), key=lambda i: hashlib.sha256(f"{seed}/{i}".encode()).digest())
        return [paths[i] for i in ranks]
    if order in ("size", "smallest"):
        return sorted(paths, key=lambda p: p.stat().st_size, reverse=order == "size")
    if order != "alternating":
        raise ValueError(f"unknown order {order}")
    by_size = sorted(paths, key=lambda p: p.stat().st_size)
    return [by_size[-1 - i // 2 if i % 2 == 0 else i // 2] for i in range(len(paths))]


def compare(folder, paths, binaries, rounds, *, compact=False, order=None, seed=0):
    paths = ordered(paths, order or ("size" if compact else "path"), seed)
    if compact:
        binaries = binaries | {"rattle-compact": binaries["rattle"]}
    refusals = [folder / REJECT] if folder.name == "django" else []
    accepted = [path for path in paths if path not in refusals]
    size = sum(path.stat().st_size for path in accepted)
    inputs = {"files": len(accepted), "bytes": size, "rejected": [str(p.relative_to(folder)) for p in refusals]}
    samples = {name: [] for name in binaries}
    for index in range(-1, rounds):
        names = list(binaries)
        rotation = names[index % len(names):] + names[:index % len(names)]
        for name in rotation:
            warm = index == -1
            before = child_seconds()
            tokens, ns, kib = run(binaries[name], paths if warm else accepted, refusals if warm else [], size,
                                  compact=name == "rattle-compact")
            cpu_ns = round((child_seconds() - before) * 1e9)
            normalized = tokens + (len(accepted) if name == "ruff" else 0)
            if inputs.setdefault("seedbed_tokens", normalized) != normalized:
                raise ValueError(f"{name} token count changed")
            if not warm:
                samples[name].append({"ns": ns, "peak_kib": kib, "process_cpu_ns": cpu_ns})
    for name, rows in samples.items():
        ms = statistics.median(row["ns"] for row in rows) / 1e6
        kib = statistics.median(row["peak_kib"] for row in rows)
        cpu = statistics.median(row["process_cpu_ns"] for row in rows) / 1e6
        print(f"{folder.name:14} {name:16} {ms:9.2f} ms {size / ms / 1000:7.2f} MB/s "
              f"{kib:8.0f} KiB {cpu:9.2f} ms process CPU", flush=True)
    return inputs | {"samples": samples}


def main():
    parser = argparse.ArgumentParser(description="Compare checked Python parsers on pinned projects on Linux")
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--binary", nargs=2, action="append", required=True, metavar=("NAME", "PATH"))
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--compact", action="store_true",
                        help="also measure Rattle's compact mode (defaults to largest first)")
    parser.add_argument("--order", choices=ORDERS, help="override the shared input order for all parsers")
    parser.add_argument("--seed", type=int, help="deterministic shuffle seed (default 0)")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    binaries = {name: Path(path).resolve(strict=True) for name, path in args.binary}
    if not {"rust", "ruff", "rattle"} <= binaries.keys() or len(binaries) != len(args.binary):
        parser.error("provide rust, ruff, rattle and distinct names for additional Rattle builds")
    if "rattle-compact" in binaries:
        parser.error("rattle-compact is reserved for --compact")
    if len(set(binaries.values())) != len(binaries) or args.rounds < 1:
        parser.error("choose distinct executables and a positive round count")
    order = args.order or ("size" if args.compact else "path")
    if args.seed is not None and order != "shuffle":
        parser.error("--seed requires --order shuffle")
    os.sched_setaffinity(0, {args.cpu})
    root = args.root.resolve()
    root.mkdir(exist_ok=True, parents=True)
    hashes = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in binaries.items()}
    report = {"cpu": args.cpu, "sha256": hashes, "order": order, "projects": {}}
    if order == "shuffle":
        report["seed"] = args.seed or 0
    for project in PROJECTS:
        paths = prepare(root, project)
        report["projects"][project] = compare(root / project, paths, binaries, args.rounds, compact=args.compact,
                                              order=order, seed=args.seed or 0)
        args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
