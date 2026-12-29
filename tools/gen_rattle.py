from __future__ import annotations

import argparse
import sys
from pathlib import Path

import gen_dispatch
import gen_parser_frames
import gen_tree
import gen_unicode_names
import gen_xid

ROOT = Path(__file__).resolve().parent.parent / "rattle/python"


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


def outputs() -> dict[Path, str]:
    definitions = gen_tree.read_module(gen_tree.SOURCE.read_text())
    tree = gen_tree.Renderer(definitions).render("#![dialect(Rust)]")
    fields = gen_tree.FieldsRenderer(definitions).render(set())
    dispatch = ROOT / "src/parser/dispatch.rt"
    dispatch_text, _, _ = gen_parser_frames.annotate("parser/dispatch", gen_dispatch.generate(dispatch))
    return {
        ROOT / "src/check/unicode.rt": gen_unicode_names.render(rattle=True),
        ROOT / "src/lexer/xid.rt": gen_xid.render().replace("pub(super) fn ", "#[total]\npub(super) fn "),
        ROOT / "src/tree.rt": tree_contracts(gen_tree.format_rust(tree)),
        ROOT / "examples/tree/fields.rt": gen_tree.format_rust(fields),
        dispatch: dispatch_text.replace(
            gen_parser_frames.CLAUSE,
            gen_parser_frames.CLAUSE + "\n        total_if { ⊤ }\n        " + gen_parser_frames.GUARD,
        ),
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
