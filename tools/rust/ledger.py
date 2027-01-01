import argparse
import os
import re
import subprocess

from reference import ROOT, SOURCES, check_snapshot

REPORT = SOURCES.with_name("coverage.tsv")
FIELDS = ("specification", "implementation", "proof", "tests")
HEADER = "\t".join(("id", *FIELDS))
EMPTY = ("-",) * len(FIELDS)
HELPERS = ["helper.read_byte", "helper.tail_byte", "helper.continuation", "helper.second_allowed",
           "helper.decode_at", "helper.whitespace_end_loop", "helper.whitespace_end",
           "helper.line_end_loop", "helper.after_byte", "helper.line_style",
           "helper.after_pair", "helper.block_end_loop", "helper.block_end",
           "helper.first_bare_cr_loop", "helper.first_bare_cr", "helper.block_style",
           "helper.scan_trivia", "helper.trivia_step", "helper.trivia_end_loop", "helper.trivia_end",
           "helper.pack_token", "helper.token_span",
           "helper.ascii_word_byte", "helper.ascii_word_end_loop", "helper.ascii_word_end",
           "helper.scan_initial", "helper.stream_token", "helper.tokenize_initial_loop",
           "helper.tokenize_initial", "helper.significant", "helper.next_significant_loop",
           "helper.next_significant", "helper.byte_index", "helper.equal_bytes", "helper.spells",
           "helper.accepts_initial", "helper.demand_initial", "helper.initial_function_span",
           "helper.initial_file_span", "helper.parse_initial", "helper.in_ranges_loop", "helper.in_ranges",
           "helper.start_pages", "helper.start_end", "helper.continue_pages", "helper.continue_end",
           "helper.unicode_step", "helper.identifier_step", "helper.identifier_or_keyword_end_loop"]
INPUT = ["input.encoding.utf8", "input.encoding.invalid", "input.byte-order-mark",
         "input.crlf", "input.shebang.removal", "input.tokenization"]


def parse(lines: list[str]) -> dict[str, tuple[str, ...]]:
    entries = {}
    for line in lines:
        key, *values = line.split("\t")
        if not key or key in entries or len(values) != len(FIELDS) or not all(values):
            raise ValueError(f"malformed or duplicate Rust coverage record {line!r}")
        entries[key] = tuple(values)
    return entries


def report(keys: list[str], ledger: str, passed: set[str], prior: str | None) -> str:
    entries = parse(ledger.splitlines())
    obligations = set(keys)
    if len(obligations) != len(keys):
        raise ValueError("duplicate Rust obligations")
    if extra := entries.keys() - obligations:
        raise ValueError(f"unknown Rust entries {sorted(extra)}")
    for key, (spec, function, proof, tests) in entries.items():
        if not spec.startswith("Spec.Rust."):
            raise ValueError(f"missing Rust specification for {key}")
        if (function, proof) != ("-", "-"):
            if not function.startswith("seedbed_rust.") or proof != function + "_spec":
                raise ValueError(f"invalid implementation or proof for {key}")
        if tests != "-":
            names = tests.split(",")
            if len(names) != len(set(names)) or not set(names) <= passed:
                raise ValueError(f"unverified or duplicate tests for {key}")
    if prior is not None:
        header, *rows = prior.splitlines()
        if header != HEADER:
            raise ValueError("unexpected previous Rust coverage format")
        for key, old in parse(rows).items():
            if key not in obligations:
                raise ValueError(f"lost Rust obligation {key}")
            for field, before, after in zip(FIELDS, old, entries.get(key, EMPTY), strict=True):
                if before != "-" and not set(before.split(",")) <= set(after.split(",")):
                    raise ValueError(f"lost {field} for {key}")
    result = [HEADER]
    for key in keys:
        result.append("\t".join((key, *entries.get(key, EMPTY))))
    return "\n".join(result) + "\n"


def previous() -> str | None:
    name = REPORT.relative_to(ROOT).as_posix()
    if subprocess.check_output(["git", "ls-tree", "HEAD", "--", name], cwd=ROOT):
        return subprocess.check_output(["git", "show", f"HEAD:{name}"], cwd=ROOT, text=True)
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = SOURCES.read_bytes()
    check_snapshot(data)
    keys = HELPERS + INPUT + [row.partition("\t")[0] for row in data.decode().splitlines()[1:]]
    env = {k: v for k, v in os.environ.items() if k not in {"GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE"}}
    ledger = subprocess.check_output(["lake", "env", "lean", "--run", "../tools/rust/Evidence.lean"],
                                     cwd=ROOT / "lean", env=env, text=True)
    tests = subprocess.check_output(["cargo", "test", "--locked", "-p", "seedbed_rust", "--lib",
                                    "--", "--format", "pretty"], cwd=ROOT, env=env, text=True)
    passed = set(re.findall(r"^test (\S+) \.\.\. ok$", tests, re.M))
    result = report(keys, ledger, passed, previous())
    if args.write:
        REPORT.write_text(result)
    elif REPORT.read_text() != result:
        raise SystemExit("Rust coverage differs from the checked evidence, run make rust-coverage")
    rows = parse(result.splitlines()[1:])
    for i, stage in enumerate(FIELDS):
        print(f"Rust {stage}, {sum(row[i] != '-' for row in rows.values())} of {len(rows)} entries")


if __name__ == "__main__":
    main()
