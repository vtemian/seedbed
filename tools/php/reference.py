import subprocess
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

ASSOC = {"left", "right", "nonassoc", "precedence"}
DECISIONS = {"shift": "shift", "reduce": "reduce", "error": "reject"}
COUNTS = {"shift": 1237, "reduce": 899, "error": 41}


def equations(xml: ET.Element) -> list[str]:
    terminals = xml.findall("grammar/terminals/terminal")
    symbols = terminals + xml.findall("grammar/nonterminals/nonterminal")
    ids = {x.attrib["name"]: int(x.attrib["symbol-number"]) for x in symbols}
    checks = []
    for rule in xml.findall("grammar/rules/rule"):
        i = int(rule.attrib["number"])
        lhs = ids[rule.findtext("lhs")]
        rhs = [ids[x.text] for x in rule.findall("rhs/symbol")]
        op = rule.get("percent_prec")
        override = "none" if op is None else f"some {ids[op]}"
        checks.append(f"rule {i} = some ⟨{lhs}, {rhs}, {override}⟩")
    tokens = {257: 2}
    checks.append("priority 2 = none")
    for terminal in terminals:
        i = ids[terminal.attrib["name"]]
        tokens[int(terminal.attrib["token-number"])] = i
        level = "none"
        if "prec" in terminal.attrib:
            assoc = terminal.attrib["assoc"]
            if assoc not in ASSOC:
                raise ValueError("unknown associativity")
            level = f"some ⟨{int(terminal.attrib['prec'])}, .{assoc}⟩"
        checks.append(f"priority {i} = {level}")
    for token in range(413):
        value = f"some {tokens[token]}" if token in tokens else "none"
        checks.append(f"terminal {token} = {value}")
    for resolution in xml.iter("resolution"):
        rule = int(resolution.attrib["rule"])
        symbol = ids[resolution.attrib["symbol"]]
        decision = DECISIONS[resolution.attrib["type"]]
        checks.append(f"conflict {rule} {symbol} = .{decision}")
    return checks


def check_reference(xml: ET.Element, lean: Path) -> None:
    counts = Counter(x.attrib["type"] for x in xml.iter("resolution"))
    if counts != COUNTS:
        raise ValueError(f"unexpected PHP conflict resolutions {counts}")
    checks = equations(xml)
    if len(checks) != 635 + 185 + 413 + sum(COUNTS.values()):
        raise ValueError("incomplete PHP reference checks")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Reference.lean"
        examples = (f"example : grammar.{eq} := by decide +kernel\n" for eq in checks)
        path.write_text("import Spec.PHP.Full.Rules\nopen Spec.PHP.Full\n" + "".join(examples))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], cwd=lean, check=True)
    print(f"PHP reference passed {len(checks)} Lean equalities including {sum(counts.values())} conflicts")
