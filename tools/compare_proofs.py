import argparse
import re
from pathlib import Path

import port_chunks
import port_examples
import port_proofs

TEXT = "seedbed_python.checkpass.text_is_eq"
OLD = "text_is"
NEW = "same_text"
FUNS = port_chunks.HOME
OPTION_ARGUMENTS = re.compile(
    r"\{m = λ (\w+)\. Option \{0\} \1\.carrier\} "
    r"⦃cm = λ (\w+)\. Option-coded \{0\} \{α = \2\.carrier\} ⦃cα = \2\.coded⦄⦄"
)


def declared(module, text):
    namespaces = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        elif re.search(r"\b(theorem|lemma)\b", line):
            match = re.fullmatch(r"(?:@\[[^]]+\] )?(private )?(?:theorem|lemma) +(\S+).*", line)
            if not match:
                raise ValueError(f"unrecognized theorem in {module}: {line}")
            name = ".".join([*namespaces, match[2]])
            yield f"_private.{module}.0.{name}" if match[1] else name


def inventory(lean):
    result = {}
    for prefix in port_proofs.PREFIXES:
        for module, path in port_examples.python_modules(lean, prefix):
            for name in declared(module, port_examples.separate(module, path.read_text())):
                if name in result:
                    raise ValueError(f"duplicate declaration of {name} in {module}")
                result[name] = {module}
    for module, names in port_examples.inventory(lean).items():
        for name in names:
            if name in result:
                raise ValueError(f"example shadows {name}")
            result[name] = {module}
    return result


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
    if "Option-coded" in signature:
        flat = re.sub(r"\n +", " ", signature)
        if OPTION_ARGUMENTS.search(flat):
            signature = OPTION_ARGUMENTS.sub(
                "{m = λ α. Option {0} α.carrier} ⦃cm = λ α. Option-coded {0} {α = α.carrier} ⦃cα = α.coded⦄⦄",
                flat,
            )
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


def proofs(draft, expected):
    seen = set()
    for path in sorted(draft.glob("*.jsonl")):
        if path.stem.split(".")[0] not in port_proofs.PREFIXES:
            continue
        for row in port_chunks.rows(path):
            name = row["lean"]
            if name not in expected:
                continue
            if name in seen:
                raise ValueError(f"duplicate theorem {name}")
            if path.stem not in expected[name] or row["kind"] != "thm" or not row["term"] or not row["sig"]:
                raise ValueError(f"expected a proof of {name} in {sorted(expected[name])}")
            seen.add(name)
            yield row, "ml." + path.stem
    port_proofs.check_coverage(seen, expected)


def statements(draft, reference, expected, required):
    results = {row["lean"]: statement(row, reference) for row, _ in proofs(draft, expected)
               if row["lean"] in required}
    port_proofs.check_coverage(results.keys(), required)
    return results


def compare(reference, implementation):
    expected = inventory(port_proofs.LEAN)
    required = port_proofs.required_proofs()
    check_text_helpers(reference, True)
    check_text_helpers(implementation, False)
    left = statements(reference, True, expected, required)
    right = statements(implementation, False, expected, required)
    print(f"Both AnTT exports contain proof terms for all {len(expected)} distinct theorems and examples")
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
