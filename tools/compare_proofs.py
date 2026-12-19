import argparse
import re
from pathlib import Path

import check_grammar
import port_chunks
import port_proofs

TEXT = "seedbed_python.checkpass.text_is_eq"
OLD = "text_is"
NEW = "same_text"
FUNS = port_chunks.HOME


def statement(row, reference):
    signature = row["sig"]
    uses = [(name, FUNS if re.fullmatch(r"ml\.SeedbedPython\.FunsPart\d+", module) else module)
            for name, module in row["uses"]]
    if not signature or not row["term"]:
        raise ValueError(f"missing proof or statement for {row['lean']}")
    if row["lean"] == TEXT and reference:
        old = f"({OLD} source range word)"
        if signature.count(old) != 1 or uses.count((OLD, FUNS)) != 1:
            raise ValueError("unexpected text_is reference")
        signature = signature.replace(old, f"({NEW} source range word)")
        uses[uses.index((OLD, FUNS))] = (NEW, FUNS)
    return signature, sorted(uses)


def check_text_helpers(draft, reference):
    expected = {NEW: "seedbed_python.parser.same_text"}
    if reference:
        expected[OLD] = "seedbed_python.check.text_is"
    found = {}
    for path in draft.glob("SeedbedPython.Funs*.jsonl"):
        for row in port_chunks.rows(path):
            name = row["name"]
            if name in (OLD, NEW):
                if name in found or not row["body"]:
                    raise ValueError(f"duplicate or empty definition of {name}")
                found[name] = row["lean"]
    if found != expected:
        raise ValueError(f"unexpected text helper definitions in {draft}")


def statements(draft, reference):
    check_text_helpers(draft, reference)
    grammar = check_grammar.GRAMMAR
    names = set(check_grammar.listed(grammar / "theorems.txt"))
    rules = check_grammar.required(check_grammar.read_rules(grammar / "python.gram"))
    names.update(f"parse_{rule.name}_spec" for rule in rules)
    results = {}
    for path in draft.glob("*.jsonl"):
        if path.stem.split(".")[0] not in port_proofs.PREFIXES:
            continue
        for row in port_chunks.rows(path):
            if row["kind"] != "thm":
                continue
            name = row["lean"]
            prefix, _, suffix = name.rpartition(".")
            if prefix not in port_proofs.REQUIRED_PREFIXES or suffix not in names:
                continue
            if name in results:
                raise ValueError(f"duplicate theorem {name}")
            results[name] = statement(row, reference)
    port_proofs.check_coverage(results.keys())
    return results


def compare(reference, implementation):
    left = statements(reference, True)
    right = statements(implementation, False)
    changed = sorted(name for name in left.keys() | right.keys() if left.get(name) != right.get(name))
    if changed:
        raise SystemExit("different AnTT statements or imports: " + ", ".join(changed))
    print(f"{len(left)} required statements and imports agree modulo text_is_eq_same_text")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Compare required AnTT statements in two draft trees")
    parser.add_argument("reference", type=Path)
    parser.add_argument("implementation", type=Path)
    args = parser.parse_args()
    compare(args.reference, args.implementation)
