"""Compare native Rattle output with oracle.php, including the reduction layout."""

import base64
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


def grammar():
    rows = Path(__file__).with_name("productions.tsv").read_text().splitlines()[1:]
    rules = {}
    for row in rows:
        number, _, lhs, rhs = row.split("\t")
        rules[512 + int(number)] = (lhs, [] if rhs == "%empty" else shlex.split(rhs, posix=False))
    names = {lhs for lhs, _ in rules.values()}
    return {k: (lhs, [s if s in names else None for s in rhs]) for k, (lhs, rhs) in rules.items()}


def tree(rows, tokens, size, rules):
    # Walk forward, folding the roots of the last k subtrees at each production.
    leaves = [t for t in tokens if t[0] not in {392, 393, 394, 397}]
    if any(t[0] == 335 for t in leaves) and leaves[-2][0] == 267:
        del leaves[-2]  # Opaque payload after __halt_compiler().
    stack = []
    cursor = 0
    for i, (kind, start, end, first) in enumerate(rows):
        if not (0 <= start <= end <= size):
            raise ValueError(f"invalid span at row {i}")
        if kind < 512:
            if first != i or leaves[cursor] != [kind, start, end]:
                raise ValueError(f"unexpected terminal at row {i}")
            cursor += 1
            lhs = None
        else:
            lhs, rhs = rules[kind]
            base = len(stack) - len(rhs)
            if base < 0:
                raise ValueError(f"missing children at row {i}")
            children = stack[base:]
            del stack[base:]
            for expected, (child, *_) in zip(rhs, children):
                if child != expected:
                    raise ValueError(f"expected {expected} under {lhs}, got {child} at row {i}")
            if children:
                left = 0 if kind == 513 else children[0][1]
                bounds = (left, children[-1][2], children[0][3])
            else:
                anchor = rows[i - 1][2] if i else 0
                bounds = (anchor, anchor, i)
            if (start, end, first) != bounds:
                raise ValueError(f"wrong subtree bounds at row {i}")
        stack.append((lhs, start, end, first))
    if cursor != len(leaves) or stack != [("$accept", 0, size, 0)]:
        raise ValueError("incomplete tree")


def run(binary, path):
    return subprocess.run([binary, path], stdout=subprocess.PIPE, timeout=10)


def compare(directory, path, source, accepted, tokens, rules):
    path.write_bytes(source)
    raw = run(directory / "tokens", path)
    actual = [list(map(int, row.split())) for row in raw.stdout.splitlines()]
    if raw.returncode or actual != tokens:
        i = next((i for i, (x, y) in enumerate(zip(actual, tokens)) if x != y), min(len(actual), len(tokens)))
        raise ValueError(f"token {i}: got {actual[i:i+1]}, expected {tokens[i:i+1]}, exit {raw.returncode}")
    parsed = run(directory / "tree", path)
    if parsed.returncode != int(not accepted):
        raise ValueError(f"expected acceptance {accepted}, exit {parsed.returncode}, output {parsed.stdout[:100]!r}")
    if accepted:
        tree([list(map(int, r.split())) for r in parsed.stdout.splitlines()], tokens, len(source), rules)
    else:
        tag, kind, offset = parsed.stdout.split()
        if tag != b"error" or not any(t[:2] == [int(kind), int(offset)] for t in tokens):
            raise ValueError(f"diagnostic outside token stream: {parsed.stdout!r}")


def main():
    directory = Path(sys.argv[1]).resolve()
    rules = grammar()
    seen = successes = 0
    with tempfile.TemporaryDirectory() as work:
        for line in sys.stdin:
            case = json.loads(line)
            if isinstance(case, int):
                if case != seen or not seen or sys.stdin.read():
                    raise SystemExit("invalid oracle count")
                print(f"Matched {seen} token streams and verdicts, including {successes} complete trees")
                return
            name, encoded, accepted, tokens = case
            try:
                compare(directory, Path(work) / "input.php", base64.b64decode(encoded), accepted, tokens, rules)
            except (ValueError, KeyError, IndexError, subprocess.TimeoutExpired) as exc:
                raise SystemExit(f"{name}: {exc}") from exc
            seen += 1
            successes += accepted
    raise SystemExit("incomplete PHP oracle output")


if __name__ == "__main__":
    main()
