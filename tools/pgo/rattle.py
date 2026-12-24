import argparse
import re
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLAIN = re.compile(rb"seedbed_python(?:::[A-Za-z_][A-Za-z_0-9]*)+")


def item_id(name):
    value = 0xCBF29CE484222325
    for part in name.split(b"::"):
        for byte in part + b"\xff":
            value = (value ^ byte) * 0x100000001B3 % (1 << 64)
    return f"{value:016x}"


def symbols(lines):
    result = {}
    for row in lines:
        fields = row.split()
        if len(fields) != 3 or fields[1] not in (b"t", b"T"):
            continue
        address, _, name = fields
        if name == b"_start" or PLAIN.fullmatch(name):
            if name in result:
                raise ValueError(f"duplicate symbol {name!r}")
            result[name] = int(address, 16)
    if b"_start" not in result or len(result) < 3:
        raise ValueError("missing entry point or Seedbed symbols")
    return result


def edges(trace, offsets):
    base = previous = None
    counts = Counter()
    for row in trace:
        fields = row.split()
        if len(fields) not in (4, 5) or fields[:2] != [b"Trace", b"0:"]:
            raise ValueError(f"unexpected QEMU trace record {row[:160]!r}")
        name = fields[4] if len(fields) == 5 else None
        if base is None:
            if name != b"_start":
                raise ValueError("expected QEMU to start at _start")
            base = int(fields[3].split(b"/")[1], 16) - offsets[name]
        elif name in offsets and previous in offsets and b"_start" not in (previous, name):
            if int(fields[3].split(b"/")[1], 16) == base + offsets[name]:
                counts[previous, name] += 1
        previous = name
    if not counts:
        raise ValueError("no Seedbed function entries in the trace")
    return counts


def profile(counts, coverage=70):
    if not 1 <= coverage <= 100:
        raise ValueError("coverage must be a percentage from 1 to 100")
    ranked = [(-n, f"c {item_id(a)} {item_id(b)}\n") for (a, b), n in counts.items()]
    selected = []
    covered = 0
    threshold = counts.total() * coverage
    for negative, line in sorted(ranked)[:1500]:
        selected.append(line)
        covered -= negative
        if covered * 100 >= threshold:
            break
    return "".join(selected)


def check_training(paths, lines, repetitions=0):
    expected = [f"accepted\t{path}" for path in paths]
    expected.extend([f"files\t{len(paths)}", f"bytes\t{sum(p.stat().st_size for p in paths)}"])
    n = len(expected)
    if lines[:n] != expected or len(lines) <= n or not re.fullmatch(r"tokens\t[1-9][0-9]*", lines[n]):
        raise ValueError("benchmark rejected training files or reported incomplete totals")
    timings = lines[n + 1:]
    if len(timings) != repetitions or any(not re.fullmatch(r"rep(\t[1-9][0-9]*){4}", row) for row in timings):
        raise ValueError("benchmark reported incomplete training repetitions")


def train(binary, paths, coverage=70, repetitions=0):
    if not paths:
        raise ValueError("empty training corpus")
    offsets = symbols(subprocess.check_output(["nm", "-n", binary]).splitlines())
    with tempfile.TemporaryFile() as inputs, tempfile.TemporaryFile() as result:
        for path in paths:
            inputs.write(f"{path}\n".encode())
        inputs.seek(0)
        command = ["qemu-x86_64", "-d", "exec,nochain", binary, str(repetitions)]
        with subprocess.Popen(command, stdin=inputs, stdout=result, stderr=subprocess.PIPE) as run:
            try:
                counts = edges(run.stderr, offsets)
            except BaseException:
                run.kill()
                raise
            if run.wait():
                raise subprocess.CalledProcessError(run.returncode, command)
        result.seek(0)
        check_training(paths, result.read().decode().splitlines(), repetitions)
    return profile(counts, coverage)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Train Rattle's O3 inliner on the Rust PGO corpus")
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repetitions", type=int, choices=(0, 1), default=0,
                        help="include one run of all benchmark stages after input selection")
    parser.add_argument("--coverage", type=int, default=70, metavar="PERCENT",
                        help="cover this percentage of observed calls (1–100, default 70)")
    args = parser.parse_args()
    if not 1 <= args.coverage <= 100:
        parser.error("--coverage must be from 1 to 100")
    paths = sorted((ROOT / "tools").glob("*.py"))
    text = train(args.binary.resolve(), paths, args.coverage, args.repetitions)
    args.output.write_text(text)
    print(f"Trained on {len(paths)} Python files, selected {len(text.splitlines())} hot calls")
