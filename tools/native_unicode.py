import re
from collections import defaultdict

import port_chunks
from native_check import loop_steps, paired_loop_proof


def arrays(draft, parts):
    modules = {m for n, m in parts.items() if re.fullmatch(r"page_\d+|pages", n)}
    return {row["name"]: row for module in modules for row in port_chunks.rows(draft / f"{module}.jsonl")
            if re.fullmatch(r"page_\d+|pages", row["name"])}


def certificate(prelude, source, data):
    rows = re.findall(r"^const PAGE_(\d+): \[u128; 128\] = \[\n(.*?)^\];", source, re.M | re.S)
    if [int(i) for i, _ in rows] != list(range(128)):
        raise ValueError("expected 128 Unicode name pages")
    if data.keys() != {"pages", *(f"page_{i}" for i, _ in rows)}:
        raise ValueError("missing extracted Unicode name arrays")
    size = re.search(r"⦄\s+(closed-\w+)\s+\(", data["pages"]["body"])
    if not size:
        raise ValueError("missing extracted Unicode name page width")
    width = size[1]

    def reveal(name, code, view):
        body = data[name]["body"].removeprefix(f"{name} =\n")
        lets, _, array = body.partition("  Array-make ")
        args = re.search(rf"⦄\s+{width}\s+(?=\()", array)
        if not args:
            raise ValueError(f"unexpected extracted array for {name}")
        return lets.replace(width, "width") + f"  reveal {code} {view} " + array[args.end():]

    refs = defaultdict(set)
    functions = "ml.SeedbedPython.FunsPart001"
    refs[functions].update([f"{width} as width", "pages"])
    for row in data.values():
        for ref, module, *original in port_chunks.references(row):
            if module.startswith("ml.SeedbedPython.Funs") and ref != width:
                refs[functions].add(ref)
            elif module.startswith("ml.Mathlib."):
                refs[module].add(" as ".join([*original, ref]))
    header = [f"from {module} use {', '.join(sorted(names))}" for module, names in refs.items()]
    blocks = ["\n".join([*header, prelude.rstrip()])]
    for i, raw in rows:
        values = [str(int(x, 16)) for x in raw.strip().removesuffix(",").split(",")]
        if len(values) != 128:
            raise ValueError(f"expected 128 words on Unicode name page {i}")
        blocks.append(f"""abbrev raw_{i} : List ℕ
raw_{i} = [ {', '.join(values)} ]

read_{i} : row page_{i} ≡ raw_{i}
unfolding page_{i}
read_{i} =
{reveal(f"page_{i}", "word_code", "word")}""")
    raw = ", ".join(f"raw_{i}" for i, _ in rows)
    paths = ", ".join(f"read_{i} t" for i, _ in rows)
    blocks.append(f"""abbrev pub raw : List (List ℕ)
raw = [ {raw} ]

pub read_table : table ≡ raw
unfolding pages
read_table =
{reveal("pages", "page_code", "row")} ∙ (λ t. [ {paths} ])""")
    return "\n\n".join(blocks) + "\n"


def unicode_move(target, paths):
    paths(target, "check", "unicode_edge", "fn unicode_edge(index: usize) -> usize",
          "UnicodeMove", "Edge", "edge_model", ("-then-index-ge81920",), ("index",), evidence={
              "-then-index-ge81920": "(inl (grind default_tactic, refl))",
              "": """(inr (known.if-index-ge81920.is,
        known.element-pages.value, known.element-pages-2.value, known.element-pages.is,
        known.element-pages-2.is, grind default_tactic))""",
          })
    paths(target, "check", "unicode_move", "fn unicode_move(state: usize, letter: u8) -> usize",
          "UnicodeMove", "Move", "move_model", ("-then-state-ge81920",), ("state", "letter"), evidence={
              "-then-state-ge81920": "(inl (grind default_tactic, refl))",
              "": """(inr (known.if-state-ge81920.is, known.if-matches.key, grind default_tactic,
        known.unicode_edge-edge.result, known.unicode_edge-edge.ensures.model, grind default_tactic))""",
          })


def unicode_name(target, paths):
    module = "from Rattle.seedbed_python.specs.UnicodeName use"
    args = ("source.now", "start", "end")
    inputs = " ".join(f"known.args.{name}" for name in args)
    move = "known.unicode_move-state"
    read = f"""(known.loop-pos-test.is, known.byte_at.result,
            known.byte_at.ensures.model, {move}.ensures.model)"""
    state = "now.source.now now.args.start now.args.end now.pos now.state"
    native = f"unicode_edges.Walk {state}"
    loop_steps(target, "unicode_name", (f"{native};", f"{native} ×\n      WalkUnicode {state};"),
               (f"{module} Walk as WalkUnicode", f"{module} unicode_begin, unicode_more"), ())
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    begin = f"unicode_begin {inputs} _ _ (grind default_tactic) (grind default_tactic)"
    more = f"""unicode_more {inputs} known.loop-pos.pos known.loop-pos.state
        known.pos.result {move}.result known.loop-pos.invariant.1 {read}
        (grind default_tactic) (grind default_tactic) known.pos.is"""
    for role, proof in (("init", begin), ("preserved", more)):
        text = paired_loop_proof(text, f"check-unicode_name-loop-pos-{role}", proof, index="pos")
    for branch in ("-then-state-eq0", ""):
        text = paired_loop_proof(text, f"check-unicode_name-returns{branch}-clause-name", index="pos")
    lib.write_text(text)
    paths(target, "check", "unicode_name", "fn unicode_name(source: &[u8], start: usize, end: usize) -> bool",
          "UnicodeName", "Name", "unicode_end", ("-then-state-eq0",), args,
          witnesses=("loop-pos.pos", "loop-pos.state", "loop-pos.invariant.1"), evidence={
              "-then-state-eq0": f"(inr ({move}.result, {read}, grind default_tactic, refl))",
              "": "(inl (grind default_tactic, grind default_tactic))",
          })
