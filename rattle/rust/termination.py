"""Generate AnTT measures for the mutually recursive Rust parser methods."""

import argparse
import re
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).parent
TARGET = ROOT / "proofs/Invariants/Termination.antt"
TYPES = {"usize": "ℕ", "bool": "Bool", "Mark": "Mark"}
HEADER = """from RattleGenerated.Prelude use ThisTarget
mod Termination ⦃this_target : ThisTarget⦄ where

from RattleGenerated.Prelude use Bool, ◌≡◌
from Prim.Native.Nat use ℕ, ◌-◌, ◌*◌, ◌+◌, ◌<◌
from RattleOwnership.References use MutValue
from Rattle.seedbed_rust.types use parser-Parser as Parser, parser-Mark as Mark
from Rattle.seedbed_rust.specs.Tokens use Remaining
use Rattle.seedbed_rust.crate.given as given
"""


def methods():
    parser = ROOT / "src/parser"
    pattern = re.compile(r"^    (?:pub\(super\) )?fn (\w+)\(&mut self([^)]*)\).*?^    \{\n(.*?)^    \}", re.M | re.S)
    for path in [parser.with_suffix(".rt"), *sorted(parser.glob("*.rt"))]:
        prefix = "parser-" if path.stem == "parser" else f"parser-{path.stem}-"
        source = path.read_text().split("#[cfg(test)]")[0]
        for name, args, body in pattern.findall(source):
            params = [TYPES[t] for t in re.findall(r": (\w+)", args)]
            yield name, (prefix + "impl-Parser-a-" + name, params, body)


def calls(body):
    return set(re.findall(r"self\.(\w+)\(", body))


def render():
    functions = dict(methods())
    edges = {fn: calls(body) & functions.keys() for fn, (_, _, body) in functions.items()}
    for via in edges:
        for targets in edges.values():
            if via in targets:
                targets.update(edges[via])
    cycle = {fn for fn in edges["expr"] if "expr" in edges[fn]}

    # Before enter, only the method rank can drop. After enter the cursor
    # measure has decreased, so even the highest callee rank fits.
    graph = {fn: calls(functions[fn][2].split("self.enter(")[0]) & cycle for fn in cycle}
    rank = {}
    for fn in TopologicalSorter(graph).static_order():
        rank[fn] = max((rank[callee] + 1 for callee in graph[fn]), default=0)
    width = max(rank.values()) + 1
    lines = [HEADER]
    for fn in sorted(cycle):
        name, params, body = functions[fn]
        signature = " → ".join(["MutValue Parser", *params, "ℕ"])
        lines += [
            f"abbrev pub {name}-size : {signature}",
            f"{name}-size p{' _' * len(params)} = Remaining p.old.frame * {width} + {rank[fn]}", "",
        ]
        loops = re.findall(r"^ +(?:while .+|loop) \{$", body, re.M)
        if not loops:
            continue
        if len(loops) != 1:
            raise ValueError(f"{fn} needs separate loop measures")
        loop = "loop-alternatives" if fn == "pattern" else "loop-self"
        inv = "now.self.old.frame ≡ now.args.self.old.frame"
        if "self.enter(" in body:
            inv = "now.outer ≡ now.args.self.old.frame × Remaining now.self.old.frame < Remaining now.outer"
        lines += [
            f"abbrev pub {name} {{𝓁}} : given.{name}-given {{𝓁, _}}",
            f"{name} = record {{",
            f"  {loop} = λ now. {inv};",
            f"  {loop}-measure = λ now. 18446744073709551616 - now.self.end;",
            "}", "",
        ]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if TARGET.read_text() != render():
            raise SystemExit("stale parser measures, run python3 termination.py")
    else:
        TARGET.parent.mkdir(parents=True, exist_ok=True)
        TARGET.write_text(render())
