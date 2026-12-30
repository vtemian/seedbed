from __future__ import annotations

import argparse
import sys
from pathlib import Path

import gen_dispatch
import gen_parser_frames
import gen_python_actions
import gen_python_certificates
import gen_python_peg
import gen_tree
import gen_unicode_names
import gen_xid

ROOT = Path(__file__).resolve().parent.parent / "rattle/python"


def xid_files() -> tuple[str, str]:
    runtime = ["ghost { use Rattle.seedbed_python.specs.XidData as xid };"]
    spec = [
        "from Rattle.seedbed_python.specs.Names use Contains, Rows, Sorted",
        "from Rattle.seedbed_python.specs.Xid use Included, Table, certify, choose, covered, either, join, selected",
        "from RattleGenerated.Prelude use cond, ltb, refl, ℕ, ◌↔◌, ◌⊎◌",
        "from std.List use [], ◌∷◌",
    ]
    limits_by_role = {}
    for role, test in (("start", gen_xid.is_start), ("continue", gen_xid.is_continue)):
        rows = gen_xid.ranges(test)
        name = f"XID_{role.upper()}"
        header, body = gen_xid.table(name, rows).split(" {\n", 1)
        runtime.append(f"#[total]\n{header}\n    ensures selection {{ result.now ≡ xid.{role} code }}\n{{\n{body}")
        size = gen_xid.CHUNK
        parts = [rows[i:i + size] for i in range(0, len(rows), size)]
        bounds = [0, *(part[0][0] for part in parts[1:]), 2**32]
        limits_by_role[role] = bounds
        selection = []
        sorted_parts = []
        for i, part in enumerate(parts):
            block = f"{role}_{i}"
            limits = f"{bounds[i]} {bounds[i + 1]}"
            spec.extend(["", f"abbrev pub {block} : Rows", f"{block} = ["])
            for j in range(0, len(part), 5):
                group = ", ".join(f"({a}, {b})" for a, b in part[j:j + 5])
                spec.append("    " + group + ("," if j + 5 < len(part) else ""))
            spec.extend(["]", "", f"pub {block}_valid : Table {limits} {block}",
                         f"{block}_valid = certify {limits} {block} refl"])
            if i + 1 < len(parts):
                selection.append(f"cond (ltb code {bounds[i + 1]}) {block} (")
                sorted_parts.append(f"choose (ltb code {bounds[i + 1]}) {block}_valid.0 (")
            else:
                selection.append(block + ")" * i)
                sorted_parts.append(f"{block}_valid.0" + ")" * i)
        spec.extend(["", f"abbrev pub {role} : ℕ → Rows", f"{role} code =",
                     *("    " + line for line in selection), "",
                     f"pub {role}_sorted : (code : ℕ) → Sorted ({role} code)",
                     f"{role}_sorted code =", *("    " + line for line in sorted_parts)])
        spec.extend(xid_membership(role, bounds))
    spec.extend(xid_inclusion(limits_by_role["start"], limits_by_role["continue"]))
    return "\n".join(runtime), "\n".join(spec) + "\n"


def xid_membership(role: str, bounds: list[int]) -> list[str]:
    # Membership in the union has no branch conditions or lookup algorithm.
    spec = []
    names = [f"{role}_{i}" for i in range(len(bounds) - 1)]
    for i, name in enumerate(names):
        spec.extend(["", f"{name}_in : Included {name} {role}",
                     f"{name}_in = selected {role} {bounds[i]} {bounds[i + 1]} "
                     f"{name} {name}_valid (λ c lo hi. grind only (lo, hi))"])
    spec.extend(["", f"abbrev pub {role.title()} : ℕ → Type 0", f"{role.title()} c =",
                 "    " + " ⊎\n    ".join(f"Contains {name} c" for name in names), "",
                 f"pub {role}_iff : (c : ℕ) → Contains ({role} c) c ↔ {role.title()} c",
                 f"{role}_iff c ="])
    for i, upper in enumerate(bounds[1:-1]):
        spec.append(f"    join (ltb c {upper}) ({names[i]}_in c) (")
    spec.append(f"    (λ h. h, {names[-1]}_in c)" + ")" * (len(names) - 1))
    return spec


def xid_inclusion(starts: list[int], continuations: list[int]) -> list[str]:
    # Each start block fits in a pair of adjacent continuation blocks.
    # AnTT checks containment of every interval and the selection boundaries.
    if len(continuations) != len(starts) + 1:
        raise ValueError("review the XID continuation blocks for this Unicode version")
    spec = []
    for i in range(len(starts) - 1):
        name = f"start_{i}"
        spec.extend(["", f"{name}_sub : Included {name} continue",
                     f"{name}_sub = covered {name} continue_{i} continue_{i + 1} "
                     f"continue_{i}_in continue_{i + 1}_in refl"])
    spec.extend(["", "pub continue_of_start : (c : ℕ) → Start c → Continue c",
                 "continue_of_start c h = (continue_iff c).0 ("])
    for i in range(len(starts) - 2):
        spec.append(f"    either (start_{i}_sub c) (")
    spec.append(f"    start_{len(starts) - 2}_sub c" + ")" * (len(starts) - 2) + " h)")
    return spec


def list_contract(tree: str, method: str, field: str) -> str:
    start = tree.index(f"    pub fn push_{method}(")
    body = tree.index(" {", start)
    return f"""{tree[:start]}    #[total]
{tree[start:body]}
        ensures {{
            let n = length self.old.{field} in
            elim result [
              | Ok span ↦ (span.start ≡ n) × (span.len ≡ length items.now) ×
                  (n + length items.now < 4294967296) ×
                  (self.new ≡ record self.old {{ {field} = self.old.{field} ++ items.now }})
              | Err e ↦ (e ≡ types.TooLarge) × (4294967296 ≤ n + length items.now) ×
                  (self.new ≡ record self.old {{
                      {field} = self.old.{field} ++ take (4294967296 - n) items.now
                  }})
            ]
        }}
    {{{tree[body + 2:]}"""


def tree_contracts(tree: str) -> str:
    tree = list_contract(tree, "list", "lists")
    tree = list_contract(tree, "identifiers", "identifiers")
    tree = list_contract(tree, "optional_list", "optional_lists")
    tree = list_contract(tree, "cmp_operators", "cmp_operators")
    push = "    pub fn push(&mut self, node: Node) -> Result<NodeId, ParseError>"
    before, after = tree.split(push + " {")
    return f"""{before}    #[total]
{push}
        ensures {{
            elim result [
              | Ok id ↦ (id.field-0 ≡ length self.old.nodes) ×
                  (length self.old.nodes < 4294967296) ×
                  (self.new ≡ record self.old {{ nodes = self.old.nodes ++ [ node ] }})
              | Err e ↦ (e ≡ types.TooLarge) × (4294967296 ≤ length self.old.nodes) ×
                  (self.new ≡ self.old)
            ]
        }}
    {{{after}"""


def dispatch_contracts(dispatch: Path) -> str:
    text, _, _ = gen_parser_frames.annotate("parser/dispatch", gen_dispatch.generate(dispatch))
    text = text.replace(
        gen_parser_frames.CLAUSE,
        gen_parser_frames.CLAUSE + "\n        total_if { ⊤ }\n        " + gen_parser_frames.GUARD,
    )
    routes = (
        ("StatementRule", "grammar", "keyword_route", "statement"),
        ("Rule", "grammar", "keyword_route", "key"),
        ("DefinitionRule", "leaves", "leaves", "definition"),
        ("TargetRule", "leaves", "leaves", "target"),
        ("Rule", "leaves", "leaves", "key"),
        ("StatementRule", "augassign", "aug", "statement"),
        ("Rule", "augassign", "aug", "key"),
        ("LambdaRule", "parameter", "param", "parameter"),
        ("Rule", "parameter", "param", "key"),
        ("PatternRule1", "numeric", "numeric", "pattern"),
        ("Rule", "numeric", "numeric", "key"),
        ("StringRule", "guarded", "guarded", "string"),
        ("PatternRule1", "guarded", "guarded", "first"),
        ("PatternRule2", "guarded", "guarded", "second"),
        ("Rule", "guarded", "guarded", "key"),
        ("PatternRule2", "double_star", "prefix", "pattern"),
        ("Rule", "double_star", "prefix", "key"),
        ("PatternRule1", "capture", "capture_rule", "pattern"),
        ("Rule", "capture", "capture_rule", "key"),
        ("PatternRule2", "starred", "star_rule", "pattern"),
        ("Rule", "starred", "star_rule", "key"),
    )
    for owner, label, module, selector in routes:
        start = text.index(f"impl {owner} {{")
        stop = text.index("\n}", start)
        frame = text.index(gen_parser_frames.CLAUSE, start, stop) + len(gen_parser_frames.CLAUSE)
        source = " source.now" if label in {"numeric", "guarded", "double_star", "capture", "starred"} else ""
        clause = (f"\n        ensures {label} {{ {module}.Routed ({module}.{selector} self){source}"
                  " state.old state.new pos budget result }")
        text = text[:frame] + clause + text[frame:]
    text = text.replace(
        "impl DefinitionRule {",
        "ghost { use Rattle.seedbed_python.specs.LeafRules as leaves };\n\nimpl DefinitionRule {",
    )
    text = text.replace(
        "impl LambdaRule {",
        "ghost { use Rattle.seedbed_python.specs.LambdaParameter as param };\n\nimpl LambdaRule {",
    )
    text = text.replace(
        "impl PatternRule1 {",
        "ghost { use Rattle.seedbed_python.specs.CaptureRule as capture_rule };\n"
        "ghost { use Rattle.seedbed_python.specs.NumericRule as numeric };\n"
        "ghost { use Rattle.seedbed_python.specs.GuardedRules as guarded };\n\nimpl PatternRule1 {",
    )
    text = text.replace(
        "impl PatternRule2 {",
        "ghost { use Rattle.seedbed_python.specs.StarRule as star_rule };\n"
        "ghost { use Rattle.seedbed_python.specs.PrefixRules as prefix };\n\nimpl PatternRule2 {",
    )
    return text.replace(
        "impl StatementRule {",
        "ghost { use Rattle.seedbed_python.specs.KeywordDispatch as keyword_route };\n"
        "ghost { use Rattle.seedbed_python.specs.AugmentedAssignment as aug };\n\nimpl StatementRule {",
    )


def outputs() -> dict[Path, str]:
    xid, xid_data = xid_files()
    definitions = gen_tree.read_module(gen_tree.SOURCE.read_text())
    tree = gen_tree.Renderer(definitions).render("#![dialect(Rust)]")
    fields = gen_tree.FieldsRenderer(definitions).render(set())
    dispatch = ROOT / "src/parser/dispatch.rt"
    routes = dispatch_contracts(dispatch)
    return {
        ROOT / "src/check/unicode.rt": gen_unicode_names.render(rattle=True),
        ROOT / "src/lexer/xid.rt": xid,
        ROOT / "specs/XidData.antt": xid_data,
        ROOT / "src/tree.rt": tree_contracts(gen_tree.format_rust(tree)),
        ROOT / "examples/tree/fields.rt": gen_tree.format_rust(fields),
        dispatch: routes,
        ROOT / "specs/PythonGrammar.antt": gen_python_peg.render(routes),
        ROOT / "specs/PythonActions.antt": gen_python_actions.render(routes),
        ROOT / "specs/PythonCertificates.antt": gen_python_certificates.render(routes),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate the Rattle tables and tree types.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if sys.version_info[:2] != (3, 14):
        raise SystemExit("run tools/gen_rattle.py with python3.14")
    stale = False
    for path, text in outputs().items():
        if not args.check:
            path.write_text(text)
        elif not path.is_file() or path.read_bytes() != text.encode():
            print(f"regenerate {path.relative_to(ROOT.parents[1])}")
            stale = True
    return int(stale)


if __name__ == "__main__":
    sys.exit(main())
