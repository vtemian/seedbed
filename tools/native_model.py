import argparse
import filecmp
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import link_rattle as link
import native_actions
import native_ascii_source
import native_atoms
import native_batch
import native_binary
import native_bytes
import native_cases
import native_check
import native_choices
import native_collect
import native_comparisons
import native_deps
import native_displays
import native_edges
import native_constant
import native_fields
import native_file
import native_guards
import native_keywords
import native_lists
import native_no_alias
import native_no_escape
import native_nodes
import native_opening
import native_rules
import native_types
import native_unicode
import native_wrappers
import native_xid
import port_chunks
import port_proofs
import port_runtime

LIBRARIES = ("Base", "Aeneas", "AeneasMeta", "Batteries", "Init", "Mathlib", "Std")
PARTS = ("SeedbedPython.Types", "SeedbedPython.FunsPart001")
ROOTS = (
    ("Proofs.CheckedFileTokenize", "tokenize_then_parse_checked_correct"),
    ("Proofs.CheckedFile", "CheckedAgrees"),
    ("Proofs.Parser.File", "parse-file_correct"),
    (port_chunks.MODULE, "plain-block-loop-eq_def"),
    (port_chunks.MODULE, "triple_block-eq_1"),
    ("Proofs.Lexical.LineLoop", "tokenize_correct"),
    (port_chunks.MODULE, "tokenize-loop-eq_def"),
    (port_chunks.MODULE, "constant-word-loop-eq_def"),
    (port_chunks.MODULE, "future_name-loop-eq_def"),
    (port_chunks.MODULE, "unicode-name-loop-eq_def"),
    (port_chunks.MODULE, "check-fields-loop-eq_def"),
    ("Proofs.Lexical.LineStart", "usize_bne"),
    (port_chunks.MODULE, "lex_dedents_loop-eq_def"),
    ("Proofs.Lexical.StackOps", "top-eq"),
    ("Proofs.Lexical.LineLoop", "ends_inside-eq"),
    ("Proofs.TokenCapacity", "token_capacity_spec"),
    ("Proofs.Lexical.DeclarationCheck", "check_declaration_eq"),
    ("Proofs.Lexical.DeclarationCheck", "second_line-name-eq"),
    ("Spec.Lexical.Encoding", "Spec-declaration_at"),
    ("Proofs.Lexical.DeclarationLoop", "declared-name-eq"),
    ("Proofs.Lexical.DeclarationLoop", "coding_f"),
    ("Proofs.Lexical.DeclarationLoop", "coding_at_of_head"),
    ("Proofs.Lexical.DeclarationLoop", "coding_at_of_not_head"),
    ("Proofs.Lexical.DeclarationScan", "at_coding_eq"),
    ("Proofs.Lexical.DeclarationScan", "coding_head"),
    ("Proofs.Lexical.DeclarationScan", "in_run-eq"),
    ("Proofs.Lexical.DeclarationScan", "scan-run-eq"),
    ("Proofs.Lexical.DeclarationScan", "spec_src-length"),
    (port_chunks.MODULE, "tokenize"),
    ("Proofs.Lexical.SourceText", "check-text-eq"),
    ("Proofs.Lexical.SourceText", "lsc_nil"),
    ("Proofs.Lexical.SourceText", "lsc_none"),
    ("Proofs.Lexical.SourceText", "lsc_decode"),
    ("Proofs.Lexical.SourceText", "shift_err-add"),
    ("Proofs.Lexical.SourceText", "shift_err-zero"),
    ("Proofs.Lexical.SourceCharacter", "Spec-decode_of_prefix"),
    ("Proofs.Lexical.SourceCharacter", "Spec-decode-ascii"),
    (port_chunks.MODULE, "decode"),
    ("Proofs.Lexical.SourceCharacter", "Spec-decode-eq-some"),
    ("Proofs.Lexical.SourceCharacter", "Spec-decode-eq-none"),
    ("Proofs.Lexical.Decode", "lt_of_get_d"),
    ("Proofs.Lexical.Decode", "decode_two_eq"),
    ("Proofs.Lexical.Decode", "decode_three_eq"),
    ("Proofs.Lexical.Decode", "decode_four_eq"),
    ("Proofs.Lexical.NameClass", "continuation_class_eq"),
    ("Proofs.Name", "payload_spec"),
    ("Proofs.Lexical.Decode", "second_in_range_iff"),
    ("Proofs.Lexical.StartState", "has_bom_eq"),
    ("Proofs.Lexical.StartState", "bom_get_d"),
    (port_chunks.MODULE, "lex-newline"),
    ("Proofs.Lexical.LineBlanks", "line-end-width-eq"),
    ("Proofs.Lexical.LineBlanks", "newline_at"),
    (port_chunks.MODULE, "lex-comment"),
    ("Proofs.Lexical.LineTokens", "scan-comment-loop-eq"),
    (port_chunks.MODULE, "seedbed_python-lexer-emit"),
    (port_chunks.MODULE, "is_continuation"),
    (port_chunks.MODULE, "interpolation"),
    (port_chunks.MODULE, "prefix_letter"),
    (port_chunks.MODULE, "prefix_radix"),
    (port_chunks.MODULE, "seedbed_python-lexer-string-literal"),
    ("Proofs.Lexical.Decode", "byte_at_get_d"),
    ("Proofs.Lexical.LineBlanks", "starts_gap_eq"),
    ("Proofs.Lexical.LineMoves", "is_line-end-eq"),
    ("Proofs.Lexical.LineMoves", "starts-name-eq"),
    ("Proofs.Lexical.LineMoves", "Proofs-Lexical-Lines-is_quote-eq"),
    ("Proofs.Lexical.NameClass", "is_name-start-eq"),
    ("Proofs.Lexical.NameClass", "is_name_continue_eq"),
    ("Proofs.Lexical.NumberScan", "seedbed_python-lexer-number-is_digit-eq"),
    ("Proofs.Lexical.NumberScan", "seedbed_python-lexer-number-is_hex_digit-eq"),
    ("Proofs.Lexical.NumberScan", "is_float_tail-eq"),
    ("Proofs.Lexical.NumberScan", "in_radix_eq"),
    ("Proofs.Parser.Assign", "at_kind_spec"),
    ("Proofs.Parser.Basic", "is_layout_spec"),
    ("Proofs.Parser.Basic", "start_offset_val"),
    ("Proofs.Parser.Basic", "last_solid_end_exact"),
    ("Proofs.Parser.Factor", "end_offset_range"),
    ("Proofs.Parser.Entry", "memo_row_clone"),
    ("Proofs.Parser.Entry", "empty_tree"),
    ("Proofs.Parser.ListFile", "parse-file-eq"),
    ("Proofs.Parser.ListFile", "module_means"),
    ("Proofs.CheckedFileChain", "check_correct"),
    ("Proofs.Parser.LoopTryTotal", "parse-statements-eq_def"),
    ("Proofs.Parser.LoopTryTotal", "repeat-statement-eq_def"),
    (port_chunks.MODULE, "repeat-statement-loop-eq_def"),
    (port_chunks.MODULE, "Tree-push-list-loop-eq_def"),
    (port_chunks.MODULE, "Tree-push-identifiers-loop-eq_def"),
    (port_chunks.MODULE, "Tree-push-optional-list-loop-eq_def"),
    (port_chunks.MODULE, "Tree-push-cmp-operators-loop-eq_def"),
    (port_chunks.MODULE, "empty-memo"),
    (port_chunks.MODULE, "max_tokens-eq_1"),
    (port_chunks.MODULE, "start_parser"),
    (port_chunks.MODULE, "parse_checked"),
    (port_chunks.MODULE, "parse-rule"),
    ("Proofs.Parser.FileRust", "seedbed_python-parser-is_significant_eq"),
    ("Proofs.Parser.FileRust", "significant_tokens-eq"),
    ("Proofs.Parser.FileRust", "ends_with_eq"),
)


def validate(folder, result):
    manifest = port_proofs.checked_manifest(result)
    if manifest != json.loads((folder / "manifest.json").read_text()):
        raise ValueError("the implementation and its proof result differ")
    if "implementation" not in manifest or manifest["modules"] or manifest["theorems"] or not manifest["grammar"]:
        raise ValueError("expected a full implementation export")
    if manifest["implementation"] != port_proofs.implementation_hashes(folder):
        raise ValueError("changed Rattle implementation")
    port_proofs.check_sources(manifest["sources"])
    if manifest["sha256"] != port_proofs.hashes(folder):
        raise ValueError("proof dump changed since extraction")


def library(result, target):
    tree = result / "tree"
    parts = native_deps.parts(result)
    roots = [(parts[name] if module == port_chunks.MODULE else module, name)
             for module, name in ROOTS]
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        src = base / "src"
        src.mkdir()
        shutil.copyfile(tree / "antt-project.json", base / "antt-project.json")
        for name in LIBRARIES:
            if (tree / "src" / name).is_dir():
                shutil.copytree(tree / "src" / name, src / name)
            file = f"{name}.antt"
            shutil.copyfile(tree / "src" / file, src / file)
        modules = native_deps.collect(result, src, roots, PARTS)
        xid = native_deps.path(src, "Proofs.Lexical.Xid")
        pages = {module for name, module in parts.items() if re.fullmatch(r"xid_(?:start|continue)_\d", name)}
        arrays = "\n\n".join(native_deps.path(src, module).read_text() for module in sorted(pages))
        xid.write_text(native_xid.accelerate(xid.read_text(), arrays))
        (src / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in [*LIBRARIES, *modules]))
        link.library(base, target)
    return parts


def contract(target, file, function, arg, clause, model, proof, *, specs="Results", reuse=False):
    module = "Rattle.seedbed_python.specs." + specs
    alias = "direct" if specs == "Results" else specs.lower()
    source = target / f"src/{file}.rt"
    signature = rf"(?m)^(#\[total\]\n[^\n]*\bfn {function}\([^\n]*\n)"
    original = re.escape(f"    ensures {{ {clause} }}\n")
    original += r"(?=(?:    ensures \w+ \{ [^\n]+ \}\n)*\{)"
    label = "" if reuse else "value "
    args = f"{arg} " if arg else ""
    clauses = rf"\1    ensures {label}{{ {clause} }}\n    ensures model {{ {alias}.{model} {args}result }}\n"
    text, count = re.subn(signature + original, clauses, source.read_text())
    if count != 1:
        raise ValueError(f"expected a total definition of {function} with its original contract")
    ghost = f"ghost {{ use {module} as {alias} }};\n"
    if ghost not in text:
        anchor = text.index("ghost {")
        text = text[:anchor] + ghost + text[anchor:]
    source.write_text(text)
    lib = target / "proofs/Lib.antt"
    returns = f"{file.replace('/', '-')}-{function}-returns"
    goal = f"{returns}-clause-model"
    evidence = f"{returns} known" if reuse else "grind default_tactic"
    inputs = f"known.args.{arg} " if arg else ""
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use {proof}\n{needs}    {goal}-goal,\n")
    lib.write_text(text + f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof} {inputs}_ ({evidence})
""")


def domain_source(domain):
    if isinstance(domain, str):
        return "Nesting", "layers", domain
    module, field = domain
    return module, module.lower(), field


def ensure_model(target, file, signature, specs, model, args, *, owner=None, recursive=False, unit=False,
                 result="result", label="model", domain=None):
    module = f"Rattle.seedbed_python.specs.{specs}"
    source = target / f"src/{file}.rt"
    indent = "    " if owner else ""
    anchor = f"{indent}{signature}\n"
    if not recursive:
        anchor = f"{indent}#[total]\n" + anchor
    alias = specs.lower()
    start = f"ghost {{ use {module} as {alias} }};\n\n"
    text = source.read_text()
    compact = anchor.rstrip() + " {\n"
    if compact in text:
        text = link.replace_once(text, compact, anchor + indent + "{\n")
    if owner:
        header = f"impl {owner} {{\n"
        if start not in text:
            text = link.replace_once(text, header, start + header)
        if header + anchor in text:
            anchor = header + anchor
    else:
        for attribute in ("#[inline]", "#[inline(always)]"):
            if attribute + "\n" + anchor in text:
                anchor = attribute + "\n" + anchor
                break
    imports = [start]
    if domain:
        scope, binder, field = domain_source(domain)
        if scope != specs:
            imports.append(f"ghost {{ use Rattle.seedbed_python.specs.{scope} as {binder} }};\n\n")
    add = "".join(line for line in imports if line.rstrip() not in text)
    text = link.replace_once(text, anchor, add + anchor)
    marker = "    total_if {" if recursive else "{\n"
    index = text.index("\n" + indent + marker, text.index(anchor))
    params = args if unit else (*args, result)
    contract = f"{alias}.{model}"
    if domain:
        contract = f"(level : ℕ) → {contract} ({binder}.{field} level)"
    clause = f"\n{indent}    ensures {label} {{ {contract} {' '.join(params)} }}"
    source.write_text(text[:index] + clause + text[index:])


def paths(target, file, function, signature, specs, model, proof, branches, args=("tokens.now",),
          reuse=False, owner=None, witnesses=(), recursive=False, unit=False, evidence=None, proof_module=None,
          result="result", label="model", domain=None):
    ensure_model(target, file, signature, specs, model, args, owner=owner, recursive=recursive, unit=unit,
                 result=result, label=label, domain=domain)
    if owner:
        function = f"impl-{owner}-{function}"
    module = f"Rattle.seedbed_python.specs.{proof_module or specs}"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = lib.read_text()
    use = f"from {module} use {proof}\n"
    if proof and use not in text:
        text = link.replace_once(text, needs, use + needs)
    if domain:
        scope, binder, field = domain_source(domain)
        use = f"use Rattle.seedbed_python.specs.{scope} as {binder}\n"
        if use not in text:
            text = link.replace_once(text, needs, use + needs)
        proof = f"λ level. {proof} ({binder}.{field} level)"
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    if not unit:
        inputs += " _"
    facts = " ".join(f"known.{w}" for w in witnesses)
    for branch in (*branches, ""):
        returns = f"{file.replace('/', '-')}-{function}-returns{branch}"
        goal = f"{returns}-clause-{label}"
        term = evidence[branch] if isinstance(evidence, dict) else evidence
        last = f"({returns} known)" if reuse else term or "(grind default_tactic)"
        arguments = f"{facts} {last}" if facts else last
        body = f"{proof} {inputs} {arguments}" if proof else arguments
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {body}
"""
    lib.write_text(text)


def memo_slots(target):
    paths(target, "parser", "memo_index", "fn memo_index(rule: Memoized) -> usize",
          "MemoSlots", "Index", "memo_index_model", (), ("rule",))
    paths(target, "parser", "encode_memo", "fn encode_memo(entry: Memo) -> MemoSlot",
          "MemoEncode", "Encode", "memo_encode_model", (), ("entry",))
    paths(target, "parser", "decode_memo", "fn decode_memo(slot: MemoSlot) -> Memo",
          "MemoSlots", "Decode", "memo_decode_model", (), ("slot",))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    goal = "parser-memo_put-check_bound-in-Some-allowed"
    text = link.replace_once(lib.read_text(), needs, f"{needs}    {goal}-goal,\n")
    lib.write_text(text + f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = λ bad.
    let failed = no_panic known.args.state.old.memo known.args.pos in
    (inl (grind only (bad, known.extra_index.ensures.value, known.in-Some.is,
        known.deref_mut-in-Some.ensures.before, with_elements)),
     λ valid. failed valid (inl (grind only (bad, known.extra_index.ensures.value, known.in-Some.is,
        known.deref_mut-in-Some.ensures.before, with_elements))))
""")


def memo_access(target):
    file = target / "specs/Memo.antt"
    text = file.read_text()
    for name in ("ReadsSlot", "ReadsRow", "reserve", "direct", "spill"):
        text = link.replace_once(text, f"abbrev {name} :", f"abbrev pub {name} :")
    text = link.replace_once(text, "\nindex_bound :", "\npub index_bound :")
    file.write_text(text)
    paths(target, "parser", "memo_get", "fn memo_get(state: &Parser, pos: usize, rule: Memoized) -> Memo",
          "MemoRead", "Get", "memo_get_model", ("-then-pos-len", "-then-index-lt2", "-then-extra-len"),
          ("state.now", "pos", "rule"), evidence="(grind default_tactic, grind default_tactic)")
    paths(target, "parser", "extra_index", "fn extra_index(memo: &mut MemoTable, pos: usize) -> Option<usize>",
          "MemoExtra", "Extra", "extra_index_model", ("-then-extra-ne0", "-else-try_from"),
          ("memo.old", "memo.new", "pos"), recursive=True, witnesses=("requires",),
          evidence="""(grind default_tactic)
    (grind only (known.ranges.memo-extra-facts.0, known.wide_words.address_space))""")
    body = (target / "proofs/Lib.antt").read_text().split("\nparser-memo_put-returns known =\n", 1)[1]
    written = body.split("\n\n", 1)[0].strip()
    paths(target, "parser", "memo_put", "fn memo_put(state: &mut Parser, pos: usize, rule: Memoized, entry: Memo)",
          "MemoWrite", "Put", "memo_put_model", ("-then-pos-len",),
          ("state.old", "state.new", "pos", "rule", "entry"), recursive=True, unit=True, evidence={
              "-then-pos-len": """(grind with_elements)
    (grind only (known.ranges.state-memo-extra-facts.0, known.wide_words.address_space))
    (grind with_elements)""",
              "": f"""({written})
    (grind only (known.ranges.state-memo-extra-facts.0, known.wide_words.address_space))
    (λ inside large. elim known.if-index-lt2.branch [
      | inl way ↦ absurd (grind only (large, way.if-index-lt2.is, known.memo_index-index.ensures.slot))
      | inr way ↦ elim way.after-match-extra_index.branch [
          | inl hit ↦ grind only (with_elements, hit.in-Some.is, way.extra_index.ensures.value,
              hit.deref_mut-in-Some.ensures.before, hit.check_bound-in-Some.ensures.value)
          | inr miss ↦ grind only (miss, way.extra_index.ensures.value)
        ]
    ])"""})
    signature = """fn remember(
    state: &mut Parser,
    pos: usize,
    rule: Memoized,
    found: Option<Hit<NodeId>>,
) -> Step<NodeId>"""
    paths(target, "parser", "remember", signature, "Remember", "Remember", "remember_model", ("-else-found",),
          ("state.old", "state.new", "pos", "rule", "found"), recursive=True,
          evidence={"-else-found": "_ known.memo_put.ensures.model (grind, grind)",
                    "": "_ known.memo_put-2.ensures.model (grind, grind)"})


MEMO_ARGS = ("source.now", "state.old", "state.new", "pos", "budget", "rule")


def memo_signature(function):
    return f"""fn {function}(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    rule: Memoized,
) -> Step<NodeId>"""


def cached_calls(target):
    paths(target, "parser", "stop_growth", "fn stop_growth(state: &Parser, rule: Memoized, pos: usize, end: usize) -> bool",
          "StopGrowth", "Stop", "stop_model", ("-then-end-pos",), ("state.now", "rule", "pos", "end"))
    paths(target, "parser", "memoized", memo_signature("memoized"), "ColdMemo", "Lookup", "lookup_model",
          ("-in_err-found",), MEMO_ARGS, recursive=True, evidence=memo_evidence("model"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))


def cached_argument(target):
    signature = "fn cached_argument(state: &Parser, pos: usize, budget: usize) -> Option<super::Hit<NodeId>>"
    read = """(grind default_tactic, λ _. (known.memo_get-node.result, known.memo_get-node.ensures.model,
        grind default_tactic))"""
    paths(target, "parser/expression", "cached_argument", signature, "CachedArgument", "Argument",
          "argument_model", ("-then-at", "-else-memo_get", "-then-at-2"), ("state.now", "pos", "budget"),
          evidence={"-then-at": "(grind default_tactic)", "-else-memo_get": read, "-then-at-2": read, "": read})


def bypass_evidence(fast, slow, branch):
    return native_choices.descending({
        branch: f"inl (grind default_tactic, {fast})",
        "": f"inr (grind default_tactic, {slow})",
    })


def memo_evidence(label):
    evidence = {
        "-in_err-found": """(λ fresh. (known.borrow-memo_dispatch.new, Err known.in_err-found.field-0,
          grind only (known.in_err-found.is, known.memo_dispatch-found.ensures.fresh), grind default_tactic))""",
        "": """(λ fresh. elim known.after-match-memo_get.branch [
          | inl way ↦ (way.borrow-memo_dispatch.new, Ok way.in_ok-found.field-0,
              grind only (way.in_ok-found.is, way.memo_dispatch-found.ensures.fresh),
              grind only (way.value-is, way.remember.ensures))
          | inr way ↦ absurd (grind only (fresh, way.after-match-memo_get-2.branch))
        ])""",
    }
    return {branch: f"(grind default_tactic) {proof.replace('ensures.fresh', 'ensures.' + label)}"
            for branch, proof in evidence.items()}


def growth_loop(target):
    ensure_model(target, "parser", memo_signature("grow"), "Growth", "Grow", MEMO_ARGS, recursive=True)
    ensure_model(target, "parser", memo_signature("grow"), "IndexGrowth", "Primary", MEMO_ARGS,
                 recursive=True, label="primary")
    ensure_model(target, "parser", memo_signature("grow"), "TargetGrowth", "Primary", MEMO_ARGS,
                 recursive=True, label="target")
    module = "Rattle.seedbed_python.specs.Growth"
    file = target / "proofs/Invariants.antt"
    old = """parser-grow = record {
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
    new = old[:-1] + """ ×
      TrackGrowth Supported now.args.source.now now.args.state.old now.args.pos now.args.budget now.args.rule
          now.state.old now.best now.best_end ×
      ActivePrimary now.args.source.now now.args.state.old now.args.pos now.args.budget now.args.rule
          now.state.old now.best now.best_end ×
      ActiveTarget now.args.source.now now.args.state.old now.args.pos now.args.budget now.args.rule
          now.state.old now.best now.best_end;"""
    imports = f"""from {module} use Supported, Track as TrackGrowth
from Rattle.seedbed_python.specs.IndexGrowth use Active as ActivePrimary
from Rattle.seedbed_python.specs.TargetGrowth use Active as ActiveTarget
"""
    file.write_text(imports + link.replace_once(file.read_text(), old, new))
    inputs = "known.args.source.now known.args.state.old known.args.pos known.args.budget known.args.rule"
    write = f"""{inputs}
    known.loop-state.state known.loop-state.best known.loop-state.best_end known.borrow-memo_put.new
    known.loop-state.invariant.1 known.memo_put.ensures.model"""
    test = """(subst (Stop known.borrow-memo_put.new known.args.rule known.args.pos known.loop-state.best_end)
        known.if-stop_growth.is known.stop_growth.ensures.model)"""

    def round_proof(update, first, later):
        return f"""{update} {test}
    known.after-if-best_end-pos.state known.after-if-best_end-pos.value
    (elim known.after-if-best_end-pos.branch [
      | inl way ↦ inl ((way.if-best_end-pos.is, way.if-budget-gt0.is),
          grind only (way.state-is, way.value-is, way.first_round-found.ensures.{first}))
      | inr way ↦ inr (grind only way.not-then-best_end-pos.branch,
          grind only (way.state-is, way.value-is, way.memo_dispatch-found.ensures.{later}))
    ])"""

    child = round_proof(write, "model", "model")
    finish = f"end_growth StaticRules {child} known.args.state.new _ (grind default_tactic)"
    hit = "known.in-Some.field-0 (grind default_tactic) known.if-end-best_end.is"
    error = "(Err known.in_err-found.field-0, known.in_err-found.is, refl)"
    last = """(elim known.after-match-found-2.branch [
      | inl way ↦ (Ok (Some way.in-Some.field-0), grind default_tactic, (way.if-end-best_end.is, grind default_tactic))
      | inr way ↦ (Ok None, grind default_tactic, grind default_tactic)
    ])"""
    initial = ["grind default_tactic", f"begin_growth StaticRules {inputs}"]
    preserved = ["grind default_tactic", f"keep_growth StaticRules {child} {hit}"]
    proofs = {
        "returns-then-stop_growth-clause-model": f"""stop_early StaticRules {write} known.args.state.new _ {test}
    (grind default_tactic) (grind default_tactic)""",
        "returns-in_err-found-clause-model": f"{finish} {error}",
        "returns-clause-model": f"{finish} {last}",
    }
    for slot, label, key, domain, first, later in (
        (2, "primary", "primaryKey", "Later", "display", "member n"),
        (3, "target", "targetKey", "TargetLater", "target_base", "target_member n"),
    ):
        args = f"""{key} atomAllowed ({domain} n) known.args.source.now known.args.pos known.args.budget known.args.rule
    known.args.state.old"""
        update = write.replace(inputs, args).replace("known.loop-state.invariant.1", f"(known.loop-state.invariant.{slot} n)")
        branch = round_proof(f"{update} known.memo_put.ensures.frame.0", first, later)
        end = f"λ n. end_loop {branch} known.args.state.new _ (grind default_tactic)"
        initial.append(f"λ n. begin_loop {args}")
        preserved.append(f"λ n. keep_loop {branch} {hit}")
        proofs[f"returns-then-stop_growth-clause-{label}"] = f"""λ n. stop_loop {update} known.args.state.new _ {test}
    (grind default_tactic) (grind default_tactic)"""
        proofs[f"returns-in_err-found-clause-{label}"] = f"{end} {error}"
        proofs[f"returns-clause-{label}"] = f"{end} {last}"
    proofs["loop-state-init"] = "(" + ", ".join(initial) + ")"
    proofs["loop-state-preserved"] = "(" + ", ".join(preserved) + ")"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = f"""from {module} use Supported as StaticRules, begin_growth, keep_growth, stop_early, end_growth
from Rattle.seedbed_python.specs.StopGrowth use Stop
from Rattle.seedbed_python.specs.IndexGrowth use Later
from Rattle.seedbed_python.specs.TargetCalls use Progress as TargetLater
from Rattle.seedbed_python.specs.GuardedGrowth use begin_loop, keep_loop, end_loop, stop_loop
from Rattle.seedbed_python.specs.DisplayChoice use Allowed as atomAllowed
from ml.SeedbedPython.Types use Memoized-primary-con as primaryKey, Memoized-t_primary-con as targetKey
"""
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    for ending, proof in proofs.items():
        goal = f"parser-grow-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def dispatch_proof(arms, rule, child, label="model"):
    cases = []
    for arm in arms:
        if f"Memoized::{rule}" in re.split(r"\s*\|\s*", arm):
            cases.append(f"grind only (way.value-is, way.{child}.ensures.{label})")
        else:
            cases.append(f"absurd (grind only (tag, way.in-{arm.split()[0].removeprefix('Memoized::')}.is))")
    return f"λ tag. {native_rules.branches(cases, 'rule')}"


def operand_memo(target):
    dispatch = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(dispatch, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14:
        raise ValueError("unexpected operand dispatch")
    bits = dispatch_proof(arms, "BitwiseOr", "bitwise_or_raw", "binary")
    star = dispatch_proof(arms, "StarExpression", "star_expression_raw", "built")
    paths(target, "parser", "memo_dispatch", dispatch, "OperandMemo", "Dispatch", "dispatch_operand",
          (), MEMO_ARGS, recursive=True, evidence=f"({bits}, {star})", label="operand")
    paths(target, "parser", "memoized", memo_signature("memoized"), "OperandMemo", "Lookup", "lookup_operand",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="operand", evidence=memo_evidence("operand"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    paths(target, "parser/expression", "parse_bitwise_or", pattern_signature("parse_bitwise_or"), "OperandMemo",
          "Bitwise", "bitwise_entry", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="operand",
          evidence=depth_evidence("memoized", "known.memoized.ensures.operand"))


def disjunction(target):
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::Disjunction") != 1:
        raise ValueError("unexpected disjunction dispatch")
    child = dispatch_proof(arms, "Disjunction", "disjunction_raw", "logic")
    paths(target, "parser", "memo_dispatch", header, "Disjunction", "Dispatch", "dispatch_or", (), MEMO_ARGS,
          recursive=True, label="disjunction", evidence=f"({child})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "Disjunction", "Lookup", "lookup_or",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="disjunction", evidence=memo_evidence("disjunction"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    for name, result, proof, call in (
        ("parse_disjunction", "Disjunction", "parse_or", "known.memoized.ensures.disjunction refl"),
        ("conditional_body", "Body", "direct_or", "known.disjunction_raw.ensures.logic"),
    ):
        signature = pattern_signature(name)
        if name == "conditional_body":
            signature = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/expression", name, signature, "Disjunction", result, proof, ("-in_err-budget",),
              MEMO_ARGS[:-1], recursive=True, label="logic", evidence=depth_evidence(name, call))


def expression_depth(cases):
    return {path: f"(λ f. {proof})" for path, proof in cases.items()}


def conditional(target):
    def suffix(child, label, end, number):
        absent = "-then-not-at" if number == 2 else "-then-not-at-2"
        cases = {absent: "(grind default_tactic)"}
        for path, proof in hit_outcomes(end, repeat=True).items():
            if path == "-else-found":
                path += f"-{number}"
            if number == 3:
                path = path.replace("-in_err-found-2", "-in_err-found-3")
                proof = proof.replace("known.in_err-found-2.", "known.in_err-found-3.")
                proof = proof.replace("known.in-Some-found.", "known.in-Some-found-2.")
            cases[path] = f"""((λ _. (known.borrow-{child}.new, known.{child}-found.result,
            known.{child}-found.ensures.{label}, {proof})), grind default_tactic)"""
        return cases

    alternative = suffix("parse_expression", "expr f", "known.finish.ensures.model", 3)
    test = suffix("parse_disjunction", "logic", alternative, 2)
    body = child_call("conditional_body", test, "known.conditional_body-found.ensures.logic")
    facts = expression_depth(native_choices.descending(body))
    signature = "fn conditional(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    paths(target, "parser/expression", "conditional", signature, "ExpressionEntry", "Condition", "conditional_model",
          tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="condition")


def lambda_expression(target):
    lib = target / "proofs/Lib.antt"
    lib.write_text("use Rattle.seedbed_python.specs.LambdaReady as lambdaready\n" + lib.read_text())
    finish = """(elim known.match-params.branch [
        | inl way ↦ (Some way.in-Some-params.field-0, way.in-Some-params.is,
            grind only (way.args-is, way.state-is, known.finish.ensures.model))
        | inr way ↦ (None, way.in-None-params.is,
            (way.borrow-empty_arguments.new, Ok way.in_ok-args.field-0,
            grind only (way.empty_arguments-args.ensures.model, way.in_ok-args.is),
            grind only (way.args-is, way.state-is, known.finish.ensures.model)))
      ])"""
    actions = {"": finish, "-in_err-args": """(None, known.in-None-params.is,
        (known.borrow-empty_arguments.new, Err known.in_err-args.field-0,
        grind only (known.empty_arguments-args.ensures.model, known.in_err-args.is), grind default_tactic))"""}
    tail = {"-then-not-at-2": "inr (grind default_tactic)"}
    for path, outcome in hit_outcomes(actions, repeat=True).items():
        tail[path] = f"""inl (grind default_tactic, (known.borrow-parse_expression.new,
            known.parse_expression-found.result, known.parse_expression-found.ensures.expr f, {outcome}))"""
    calls = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    for path, body in tail.items():
        calls[path] = f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            ((known.match-found.value-field-0, known.match-found.value-field-1),
            elim known.match-found.branch [
              | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
              | inr way ↦ grind only (way.in-None.is, way.value-field-0-is, way.value-field-1-is)
            ], {body}))"""
    arms = {"-then-not-at": "λ _. inr (grind default_tactic)"}
    for path, call in calls.items():
        arms[path] = f"""λ ready. inl (grind default_tactic, (ready (grind default_tactic),
            (known.borrow-parse_lambda_params.new, known.parse_lambda_params-found.result,
            (λ all. known.parse_lambda_params-found.ensures.model
                (lambdaready.lambda_ready known.args.source.now f _ all
                    known.args.state.old (known.args.pos + 1))), {call})))"""
    cases = expression_depth(native_choices.descending(arms))
    paths(target, "parser/expression", "parse_lambdef", pattern_signature("parse_lambdef"), "ExpressionEntry", "Lambda",
          "lambda_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases, label="lambda")
    full = choice_evidence("conditional", "known.parse_lambdef.ensures.lambda f",
                           "known.conditional-found.ensures.condition f")
    signature = "fn expression_full(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    paths(target, "parser/expression", "expression_full", signature, "ExpressionEntry", "Complete", "full_model",
          ("-in_err-found", "-in-Some"), MEMO_ARGS[:-1], recursive=True, evidence=expression_depth(full), label="full")


def star_entry(target):
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::StarExpression") != 1:
        raise ValueError("unexpected star expression dispatch")
    child = dispatch_proof(arms, "StarExpression", "star_expression_raw", "star")
    paths(target, "parser", "memo_dispatch", header, "StarEntry", "Dispatch", "dispatch_star", (), MEMO_ARGS,
          recursive=True, label="star", evidence=f"({child})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "StarEntry", "Lookup", "lookup_star",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="star", evidence=memo_evidence("star"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    paths(target, "parser/expression", "parse_star_expression", pattern_signature("parse_star_expression"), "StarEntry",
          "Entry", "parse_star", ("-in_err-budget", "-then-not-at"), MEMO_ARGS[:-1], recursive=True, label="star",
          evidence=expression_depth(bypass_evidence("(known.parse_expression.ensures.expr f)",
                                                    "(known.memoized.ensures.star f)", "-then-not-at")))
    star = native_nodes.evidence("starred", {}, child_call, choice_evidence, proof="operand f")
    choice = choice_evidence("starred", "(known.parse_expression.ensures.expr f)", "known.starred-found.ensures.star f")
    for name, result, proof, facts in (("starred", "Starred", "starred_node", star),
                                       ("star_expression_raw", "Raw", "star_expr_choice", choice)):
        header = pattern_signature(name)
        if name == "starred":
            header = "fn starred(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/expression", name, header, "StarEntry", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, label="star",
              evidence=expression_depth(facts))


def expression_entry(target):
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::Expression") != 1:
        raise ValueError("unexpected expression dispatch")
    child = dispatch_proof(arms, "Expression", "expression_raw", "expr")
    paths(target, "parser", "memo_dispatch", header, "ExpressionEntry", "Dispatch", "dispatch_expr", (), MEMO_ARGS,
          recursive=True, label="expr", evidence=f"({child})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "ExpressionEntry", "Lookup", "lookup_expr",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="expr", evidence=memo_evidence("expr"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    paths(target, "parser/expression", "parse_expression", pattern_signature("parse_expression"), "ExpressionEntry",
          "Expression", "parse_expr", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="expr",
          evidence=expression_depth(depth_evidence("memoized", "known.memoized.ensures.expr f refl")))

    def attempt(who, tail):
        return f"""inl (grind only (known.can_try_primary.ensures.model, {who}.if-can_try_primary.is),
            ({who}.sub.passed, {who}.borrow-parse_primary.new, {who}.parse_primary-found.result,
             {who}.parse_primary-found.ensures.nested f, {tail}))"""

    error = "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"
    hit = """inr (inr (known.in-Some.field-0, grind default_tactic,
            inl (grind only (known.ends_expression.ensures.model, known.if-ends_expression.is),
                grind default_tactic, known.end-state)))"""
    full = "(known.if-can_try_primary.state, way.state-is, known.expression_full.ensures.full f)"
    retry = f"""inr (elim way.not-in-Some.branch [
          | inl empty ↦ inl (grind only (way.in_ok-found.is, empty.in-None.is), {full})
          | inr long ↦ inr (long.in-Some.field-0, grind only (way.in_ok-found.is, long.in-Some.is),
              inr (grind only (long.ends_expression.ensures.model, long.if-ends_expression.is), {full}))
        ])"""
    fallback = f"""elim known.if-can_try_primary.branch [
        | inl way ↦ {attempt("way", retry)}
        | inr way ↦ inr (grind only (known.can_try_primary.ensures.model, way.if-can_try_primary.is), {full})
      ]"""
    close = "grind only (known.closing_delimiter.ensures.model, known.if-closing_delimiter.is)"
    paths(target, "parser/expression", "expression_raw", pattern_signature("expression_raw"), "ExpressionEntry",
          "Raw", "raw_expression_model", ("-then-closing_delimiter", "-in_err-found", "-then-ends_expression"), MEMO_ARGS[:-1],
          recursive=True, label="expr", evidence=expression_depth({
              "-then-closing_delimiter": f"(inl ({close}, grind default_tactic))",
              "-in_err-found": f"(inr ({close}, {attempt('known', error)}))",
              "-then-ends_expression": f"(inr ({close}, {attempt('known', hit)}))",
              "": f"(inr ({close}, {fallback}))",
          }))


def argument_signature(name):
    header = pattern_signature(name).replace("NodeId", "(Vec<NodeId>, Vec<NodeId>)")
    return header if name.startswith("parse_") else header.removeprefix("pub(super) ")


def parameter_calls(field, label, paths, facts, names, *, final=False, transport=None, unconditional=False):
    state = "args.state.new" if final else f"borrow-{field}.new"
    child = f"known.{field}-{label}.ensures.model"
    proof = f"{transport} {child}" if transport else f"grind only ({facts}, {child})"
    if unconditional:
        proof = f"(λ _. {proof})"
    head = f"""(known.{state}, known.{field}-{label}.result,
        {proof}, """
    fail = f"""inl (known.in_err-{label}.field-0, known.in_err-{label}.is,
        grind default_tactic, grind default_tactic))"""
    result = {f"-in_err-{label}": head + fail}
    for path, tail in paths.items():
        result[path] = head + f"""inr (known.in_ok-{label}.field-0, known.in_ok-{label}.is,
        λ {names}. {tail}))"""
    return result


def parameter_entry(target):
    module = "ParameterEntry"
    file = "parser/parameter"
    args = MEMO_ARGS[:-1]
    header = pattern_signature("shared_end").removeprefix("pub(super) ")
    header = header.replace("\n)", "\n    prefix: (Sequence, PairSequence),\n)")
    finish = """(grind only (pos, groups, ending, no_names, known.new.ensures.value,
            known.finish_parameters.ensures.model))"""
    calls = parameter_calls("optional_star_etc", "star", {"": finish}, None, "t ending",
                            transport="parameterparts.at_star (λ j. (groups j).1.end)")
    paths(target, file, "shared_end", header, module, "Shared", "shared_end_model",
          ("-in_err-star",), (*args, "prefix"), recursive=True,
          evidence={k: f"(λ p pos x y groups. {v})" for k, v in calls.items()})

    def restore(proof):
        return f"(known.args.pos, known.args.budget, pos, budget, {proof})"

    first = restore("known.parameters_full-then-at.ensures.model")
    second = restore("known.parameters_full-then-at-2.ensures.model")
    shared = restore("known.shared_end.ensures.model x y (grind only (plain, pairs))")
    ends = {
        "-then-at-2": f"(λ _. {second}, λ diff. inl (grind default_tactic, {second}))",
        "": f"(grind default_tactic, λ diff. inr (grind default_tactic, {shared}))",
    }
    defaulted = parameter_calls("repeat_param_with_default", "defaulted", ends,
                                "plain, known.inner.is, known.new-2.ensures.value", "j start y pairs")
    after = {"-then-at": f"inl (grind default_tactic, {first})"}
    after.update({k: f"inr (grind default_tactic, {v})" for k, v in defaulted.items()})
    prefix = parameter_calls("repeat_param_no_default", "plain", after,
                             "known.inner.is, known.new.ensures.value", "q begin x plain")
    branches = {"-then-budget-le64": "(λ _. known.parameters_full.ensures.model, grind default_tactic)"}
    branches.update({k: f"(grind default_tactic, λ high p b pos budget. {v})" for k, v in prefix.items()})
    header = "fn parameters_body(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    paths(target, file, "parameters_body", header, module, "Body", "parameters_body_model",
          tuple(k for k in branches if k), args, recursive=True, evidence=branches)
    for rule, child in (("parameters", "parameters_body"), ("params", "parse_parameters")):
        name = f"parse_{rule}"
        paths(target, file, name, pattern_signature(name), module, rule.title(), rule + "_model",
              ("-in_err-budget",), args, recursive=True, evidence=depth_evidence(child))


LAMBDA_PARTS = (
    ("from ml.SeedbedPython.FunsPart021 use parse-slash_no_default, parse-slash_with_default, parse-star_etc, parameters_full,",
     """from ml.Proofs.Parser.LambdaTotal use parse-lambda-params-eq_def, parse-lambda-parameters-eq_def,
    seedbed_python-parser-lambda-slash_no_default-parameters-eq_def as left_eq,
    seedbed_python-parser-lambda-slash_with_default-parameters-eq_def as right_eq,
    seedbed_python-parser-lambda-plain-parameters-eq_def as plain_rule_eq,
    seedbed_python-parser-lambda-defaulted_parameters-eq_def as default_rule_eq,
    seedbed_python-parser-lambda-star-parameters-eq_def as star_rule_eq
from ml.SeedbedPython.FunsPart001 use parse-lambda-slash_no_default,
    seedbed_python-parser-lambda-finish-parameters as finish
from ml.SeedbedPython.FunsPart023 use parse-lambda-slash_with_default, parse-lambda-star_etc, parse-lambda-params,
    parse-lambda-parameters,"""),
    (",\n    seedbed_python-parser-lambda-finish-parameters as finish\nfrom ml.SeedbedPython.Types", "\nfrom ml.SeedbedPython.Types"),
    ("BuildArguments use Parameters", "BuildArguments use Lambda as Parameters"),
    ("Domain, Claim, leaf, alt, prove", "Domain, Claim, leaf, depth, alt, prove"),
    ("specs.ParameterSlash use Input as Left, DefaultInput as Right, plain, defaults, advanced",
     """specs.LambdaGroups use Input as Right, plain, defaults
from Rattle.seedbed_python.specs.LambdaStar use free
from Rattle.seedbed_python.specs.ParameterSlash use advanced"""),
    ("specs.ParameterTail use", "specs.LambdaTail use"),
    ("parse-slash_no_default Left", "parse-lambda-slash_no_default free"),
    ("parse-slash_with_default Right", "parse-lambda-slash_with_default Right"),
    ("parse-star_etc StarInput", "parse-lambda-star_etc StarInput"),
    ("    let next = alt word_code node in\n    next left", "    let next = alt word_code node in\n    depth word_code node (next left"),
    ("(leaf word_code node star_rule star_plan.1))))", "(leaf word_code node star_rule star_plan.1)))))"),
    *((f"prove word_code node {name} {name.removesuffix('_rule')}_plan refl",
       f"prove word_code node {name} {name.removesuffix('_rule')}_plan (λ j src s p b. {name}_eq src s p b j)")
      for name in ("left", "right", "plain_rule", "default_rule", "star_rule")),
    ("Claim word_code node parameters_full", "Claim word_code node parse-lambda-parameters"),
    ("prove word_code node parameters_full full refl\n",
     """prove word_code node parse-lambda-parameters full
    (λ j src s p b. parse-lambda-parameters-eq_def src s p b j)

abbrev entry : Node
entry = depth word_code node (leaf word_code node parse-lambda-parameters Input)

abbrev pub ParamsInput : Domain
ParamsInput = entry.1

abbrev pub Params : Evidence
Params = Claim word_code node parse-lambda-params ParamsInput

pub lambda_params_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    entry.2 xs old new i d r → Params xs old new i d r
lambda_params_model = prove word_code node parse-lambda-params entry
    (λ j src s p b. parse-lambda-params-eq_def src s p b j)
"""),
)


def parameter_parts(target, *, is_lambda=False):
    module = "LambdaParts" if is_lambda else "ParameterParts"
    scope = module.lower()
    grammar = "parse_lambda_" if is_lambda else "parse_"
    args = MEMO_ARGS[:-1]
    lib = target / "proofs/Lib.antt"
    use = f"use Rattle.seedbed_python.specs.{module} as {scope}\n"
    if is_lambda:
        proofs = tuple(f"{form}_plan_model" for form in ("left", "right", "plain", "default", "star"))
        proofs += ("parameters_full_model",)
        (target / "specs/LambdaParts.antt").write_text(lambda_source("ParameterParts", proofs, LAMBDA_PARTS))
    else:
        use += "from Rattle.seedbed_python.specs.FileTail use empty_eq as no_names\n"
    lib.write_text(use + lib.read_text())

    def finish(facts):
        return f"(grind only (pos, {facts}, known.finish_parameters.ensures.model))"

    def tail(facts, default=False, direct=False):
        child, label = ("optional_star_etc", "star") if default else ("parameters_tail", "tail")
        move = None if direct else f"{scope}.at_{label} (λ t. (items t).end)"
        return parameter_calls(child, label, {"": finish("ending, " + facts)}, "pos", "t ending", transport=move)

    def group(slash=False, default=False):
        if slash:
            calls = tail("names, items")
        else:
            blanks = "known.new-2.ensures.value" + (", known.new-3.ensures.value" if default else "")
            calls = tail("items, no_names, " + blanks, default)
            calls = {k: f"(grind default_tactic, λ diff. {v})" for k, v in calls.items()}
            calls["-then-end-pos"] = "(grind default_tactic)"
        form, label = ("with", "defaulted") if default else ("no", "plain")
        start = "lambdagroups.start_required (λ t. known.args.pos) known.new.ensures.value"
        return parameter_calls(f"repeat_param_{form}_default", label, calls, "known.new.ensures.value",
                               ("j start" if slash else "p pos") + " q items",
                               transport=start if is_lambda and default else None,
                               unconditional=is_lambda and not default)

    def hit(rule, calls):
        child = grammar + rule
        checked = f"(λ _. known.{child}-found.ensures.model)" if is_lambda and rule == "slash_no_default" else None
        proof = child_call(child, {k: f"(λ x names. {v})" for k, v in calls.items()}, checked)
        return {k: f"(λ p pos. {v})" for k, v in proof.items()}

    right = tail("names, no_names, known.new.ensures.value, known.new-2.ensures.value", direct=True)
    star = {"": "(known.empty_parts-parts.result, known.empty_parts-parts.ensures.model, λ a eq. " + finish("names, eq") + ")"}
    rules = {
        "slash_no_default_parameters": ("LeftGroup", "left_plan", hit("slash_no_default", group(slash=True))),
        "slash_with_default_parameters": ("RightGroup", "right_plan", hit("slash_with_default", right)),
        "plain_parameters": ("Plain", "plain_plan", group()),
        "defaulted_parameters": ("Defaulted", "default_plan", group(default=True)),
        "star_parameters": ("Star", "star_plan", hit("star_etc", star)),
    }
    full = native_choices.ordered(tuple(rules), choice_evidence, "known.star_parameters.ensures.model")
    entry = "parse_lambda_parameters" if is_lambda else "parameters_full"
    rules[entry] = ("Full", "parameters_full", native_choices.descending(full) if is_lambda else full)
    if is_lambda:
        call = native_choices.descending({"": "known.parse_lambda_parameters.ensures.model"})
        rules["parse_lambda_params"] = ("Params", "params", call)
    for name, (model, proof, cases) in rules.items():
        header = pattern_signature(name)
        if name not in ("parse_lambda_parameters", "parse_lambda_params"):
            header = header.removeprefix("pub(super) ")
        if name in ("plain_parameters", "star_parameters", "parameters_full"):
            header = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/lambda" if is_lambda else "parser/parameter", name, header, module, model,
              ("lambda_" if is_lambda else "") + proof + "_model",
              tuple(k for k in cases if k), args, recursive=True, evidence=cases)


def lambda_source(name, proofs, changes):
    source = (link.RATTLE / f"linked/{name}.antt").read_text().replace("parser-parameter-", "parser-lambda-")
    for old, new in changes:
        source = link.replace_once(source, old, new)
    for proof in proofs:
        source = source.replace(proof, "lambda_" + proof)
    return source


LAMBDA_TAIL = (
    ("from ml.SeedbedPython.FunsPart021 use parse-star_etc, parse-kwds,",
     """from ml.Proofs.Parser.LambdaTotal use parse-lambda-star_etc-eq_def,
    seedbed_python-parser-lambda-optional-star_etc-eq_def as optional_eq,
    seedbed_python-parser-lambda-parameters-tail-eq_def as read_eq
from ml.SeedbedPython.FunsPart001 use parse-lambda-kwds
from ml.SeedbedPython.FunsPart023 use parse-lambda-star_etc,"""),
    ("use Annotation, Annotation-plain-con as ordinary, Annotation-star-con as unpacked,\n    NameDefaultPair-coded",
     "use NameDefaultPair-coded"),
    ("specs.DefaultRun use", "specs.LambdaRun use"),
    ("from Rattle.seedbed_python.specs.ParameterFollow use KwInput\n",
     "from Rattle.seedbed_python.specs.LambdaStar use NamedInput, BareInput, free\n"),
    ("StepStar, NamedInput, BareInput, Bound", "StepStar, Bound"),
    ("""abbrev try_name : Annotation → StarPlan → StarPlan
try_name w = alt star value (λ src s p b. named src s p b w) (NamedInput w)

""", ""),
    ("parse-kwds KwInput", "parse-lambda-kwds free"),
    ("(try_name ordinary (try_name unpacked (alt star value bare BareInput last)))",
     "(alt star value named NamedInput (alt star value bare BareInput last))"),
    ("Claim star value parse-star_etc StarInput", "Claim star value parse-lambda-star_etc StarInput"),
    ("prove star value parse-star_etc choice refl",
     "prove star value parse-lambda-star_etc choice (λ j src s p b. parse-lambda-star_etc-eq_def src s p b j)"),
    ("""    chain (matches star) stars (resume p) (view value) fields new new r (Cases r (blank i) take)
        (parse-star_etc src s p b) v (call ready src s p b bytes same pos budget) h (finish i p r new pos)""",
     """    let z = chain (matches star) stars (resume p) (view value) fields new new r (Cases r (blank i) take)
        (parse-lambda-star_etc src s p b) v (call ready src s p b bytes same pos budget) h (finish i p r new pos) in
    (z.0, (λ j. optional_eq src s p b j) ∙ z.1, z.2)"""),
    ("    chain seq tail (next src n) group parts", "    let z = chain seq tail (next src n) group parts"),
    ("refl, λ j. (eq j, last j))))\n",
     "refl, λ j. (eq j, last j)))) in\n    (z.0, (λ j. read_eq src s p n j) ∙ z.1, z.2)\n"),
)


def parameter_tail(target, *, is_lambda=False):
    file = "parser/lambda" if is_lambda else "parser/parameter"
    module = "LambdaTail" if is_lambda else "ParameterTail"
    scope = "lambdaend" if is_lambda else "parameterend"
    prefix = "lambda_" if is_lambda else ""
    rule = f"parse_{prefix}star_etc"
    kwds = f"known.parse_{prefix}kwds-found"
    args = MEMO_ARGS[:-1]
    lib = target / "proofs/Lib.antt"
    lib.write_text(f"use Rattle.seedbed_python.specs.{module} as {scope}\n" + lib.read_text())
    if is_lambda:
        proofs = ("star_etc_rule", "optional_star_model", "parameters_tail_model")
        (target / "specs/LambdaTail.antt").write_text(lambda_source("ParameterTail", proofs, LAMBDA_TAIL))

    def attempt(child, retry):
        if child == "bare":
            return choice_evidence("star_without_name", retry)
        if child == "named":
            return choice_evidence("star_with_name", retry)
        occurrence = 1 if child == "plain" else 2
        field = "star_with_name-found" if occurrence == 1 else "star_with_name-found-2"
        proof = f"(known.{field}.ensures.model model.Annotation-{child}-con refl)"
        return choice_evidence("star_with_name", retry, proof, occurrence=occurrence)

    attempts = ("named", "bare", "kwds") if is_lambda else ("plain", "star", "bare", "kwds")
    arms = native_choices.ordered(attempts, attempt, "LAST")
    retry = arms.pop("")
    checked = f"(λ _. {kwds}.ensures.model)" if is_lambda else f"{kwds}.ensures.model"
    last = f"""(known.args.state.new, {kwds}.result, {checked}, """
    build = f"""(λ x same. (known.star_etc.result, grind only (same, {scope}.empty,
        known.new.ensures.value, known.star_etc.ensures.model), λ u value. (grind default_tactic)))"""
    count = len(attempts)
    for path, tail in hit_outcomes(build, hit=f"in-Some-found-{count - 1}").items():
        arms[path.replace("in_err-found", f"in_err-found-{count}")] = retry.replace(
            "LAST", last + tail.replace("known.in_err-found.", f"known.in_err-found-{count}.") + ")")
    branches = native_choices.descending(arms)
    header = pattern_signature(rule).replace("NodeId", "StarEtc")
    paths(target, file, rule, header, module, "Star", prefix + "star_etc_rule",
          tuple(k for k in branches if k), args, recursive=True, evidence=branches)

    def signature(name, result):
        return pattern_signature(name).removeprefix("pub(super) ").replace("Step<NodeId>", f"Result<{result}, ParseError>")

    paths(target, file, "optional_star_etc", signature("optional_star_etc", "StarTail"), module, "Optional",
          prefix + "optional_star_model", ("-in_err-found",), args, recursive=True,
          witnesses=(f"{rule}-found.result", f"{rule}-found.ensures.model"))
    start = "(grind only (known.new.ensures.value, known.repeat_param_with_default-defaulted.ensures.model)) "
    if is_lambda:
        start = """(lambdagroups.start_required (λ t. known.args.pos) known.new.ensures.value
        known.repeat_param_with_default-defaulted.ensures.model) """
    end = """(inr (known.in_ok-defaulted.field-0, known.in_ok-defaulted.is,
        (known.optional_star_etc-star.result, known.optional_star_etc-star.ensures.model, grind default_tactic)))"""
    paths(target, file, "parameters_tail", signature("parameters_tail", "ParametersTail"), module, "Parameters",
          prefix + "parameters_tail_model", ("-in_err-defaulted", "-in_err-star"), args, recursive=True,
          witnesses=("borrow-repeat_param_with_default.new", "repeat_param_with_default-defaulted.result"),
          evidence={"-in_err-defaulted": start + "(inl (known.in_err-defaulted.field-0, known.in_err-defaulted.is, refl, known.end-state))",
                    "-in_err-star": start + end, "": start + end})


def parameter_star(target, *, is_lambda=False):
    file = "parser/lambda" if is_lambda else "parser/parameter"
    module = "LambdaStar" if is_lambda else "ParameterStar"
    scope = module.lower()
    lib = target / "proofs/Lib.antt"
    lib.write_text(f"use Rattle.seedbed_python.specs.{module} as {scope}\n" + lib.read_text())
    args = MEMO_ARGS[:-1]

    def header(name, annotation=False):
        if name == "star_with_name" and is_lambda:
            return f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        text = pattern_signature(name).removeprefix("pub(super) ")
        if annotation:
            text = text.replace("\n)", "\n    annotation: Annotation,\n)")
        return text

    if not is_lambda:
        paths(target, file, "parse_vararg", header("parse_vararg", True), module, "Vararg", "parse_vararg_model", (),
              (*args, "annotation"), recursive=True, evidence="""(elim known.match-annotation.branch [
            | inl way ↦ inl (grind default_tactic)
            | inr way ↦ inr (grind default_tactic) ])""")
        signature = header("optional_kwds").replace("Step<NodeId>", "Result<(Option<NodeId>, usize), ParseError>")
        paths(target, file, "optional_kwds", signature, module, "Kwds", "optional_args_model", ("-in_err-found",),
              args, recursive=True, witnesses=("parse_kwds-found.result", "parse_kwds-found.ensures.model"))

    def collect(named):
        field = "star_etc-value" if named else "star_etc"
        proof = "vararg, " if named else ""
        finish = f"""(known.{field}.result,
            grind only ({proof}entries, last, known.{field}.ensures.model), λ u value. (grind default_tactic))"""
        tail = parameter_calls("optional_kwds", "kwds", {"": finish}, None, "z last", final=True,
                               transport=f"{scope}.at_end (λ t. (entries t).end)")
        if not named:
            same = "grind only (same, start, entries, known.if-end-add.is)"
            tail = {k: f"(λ same. absurd ({same}), λ diff. {v})" for k, v in tail.items()}
            tail["-then-end-add"] = f"""(λ same. (known.no_match-then-end-add.ensures.value, known.end-state),
                λ same. absurd ({same}))"""
        init = "known.new.ensures.value"
        shift = "lambdastar.start_optional (λ t. {}) known.new.ensures.value"
        start = shift.format("known.in-Some.field-0.end" if named else "known.args.pos + 2") if is_lambda else None
        return parameter_calls("repeat_param_maybe_default", "keywords", tail, init, "p start q entries",
                               transport=start)

    tail = {k: f"(λ x vararg. {v})" for k, v in collect(True).items()}
    child, proof = "parse_vararg", "(known.parse_vararg-found.ensures.model w tag)"
    if is_lambda:
        child, proof = "parse_lambda_param_no_default", "(λ _. known.parse_lambda_param_no_default-found.ensures.model)"
    named = {"-then-not-at": "inr (grind default_tactic)"}
    named.update({k: f"inl (grind default_tactic, {v})" for k, v in child_call(child, tail, proof).items()})
    binder = "" if is_lambda else "λ w tag. "
    named = {k: f"({binder}{v})" for k, v in named.items()}
    bare = {"-then-not-at": "(grind default_tactic)"}
    both = """grind only (known.at.ensures.value, known.if-not-at.is, known.at-else-not-at.ensures.value,
            known.if-not-at-else-not-at.is)"""
    bare.update({k: f"((λ both. {v}), λ bad. absurd (bad ({both})))" for k, v in collect(False).items()})
    prefix = "lambda" if is_lambda else "star"
    named_args = args if is_lambda else (*args, "annotation")
    for fn, model, proof, facts, inputs in (
        ("star_with_name", "Named", prefix + "_name_model", named, named_args),
        ("star_without_name", "Bare", prefix + "_bare_model", bare, args),
    ):
        paths(target, file, fn, header(fn, inputs != args).replace("NodeId", "StarEtc"), module, model, proof,
              tuple(k for k in facts if k), inputs, recursive=True, evidence=facts)


def parameter_slash(target, *, is_lambda=False):
    grammar = "lambda" if is_lambda else "parameter"
    module = "LambdaGroups" if is_lambda else "ParameterSlash"
    if is_lambda:
        lib = target / "proofs/Lib.antt"
        lib.write_text("use Rattle.seedbed_python.specs.LambdaGroups as lambdagroups\n" + lib.read_text())
    for form, kind, output in (("no", "Plain", "Vec<NodeId>"), ("with", "Default", "SlashWithDefault")):
        if is_lambda and form == "no":
            continue
        prefix = "lambda" if is_lambda else kind.lower()
        name = f"slash_{form}_default"
        child = name + "_then"
        header = pattern_signature(child).removeprefix("pub(super) ").replace("\n)", "\n    follow: Follow,\n)")
        taken = "grind default_tactic"
        if form == "with":
            taken = """(λ _. (known.slash_with_default-value.result,
            grind only (plain, pairs, known.slash_with_default-value.ensures.model),
            λ z value. (grind default_tactic)))"""
        group_eq = "plain" if form == "no" else "pairs"
        test = f"(known.follows.result, grind only (tag, {group_eq}, known.follows.ensures.model), {{}}, grind default_tactic)"
        tails = {"-then-not-at": "(grind default_tactic, λ diff. inr (grind default_tactic))"}
        if is_lambda:
            taken = taken.replace("λ _.", "λ yes.").replace("λ z value. (grind default_tactic)", """λ z value.
            (grind only (yes, pairs, known.follows.ensures.bound), known.end-state,
             grind only (tag, pairs, value, known.width.ensures.model, known.matched.ensures.value))""")
            tails["-then-not-at"] = """(grind default_tactic, λ diff. inr
                (grind only (known.after-if-end-end-2.branch, diff, start, plain, pairs),
                 (known.no_match.ensures.value, known.end-state)))"""
        for path in ("-then-not-follows", ""):
            seen = test.format("grind default_tactic" if path else taken)
            at = f"grind only ({group_eq}, known.at.ensures.value, known.if-not-at.is)"
            tails[path] = f"(grind default_tactic, λ diff. inl ({at}, {seen}))"
        if form == "with":
            start = "lambdagroups.start_required (λ t. (plain t).end) known.new-2.ensures.value" if is_lambda else None
            tails = parameter_calls("repeat_param_with_default", "defaulted", tails, "plain, known.new-2.ensures.value",
                                    "j start y pairs", transport=start)
        calls = parameter_calls("repeat_param_no_default", "plain", tails, "known.new.ensures.value",
                                "p pos x plain", unconditional=is_lambda)
        paths(target, f"parser/{grammar}", child, header.replace("NodeId", output), module, kind + "Then",
              prefix + "_slash_then", tuple(k for k in calls if k), (*MEMO_ARGS[:-1], "follow"),
              recursive=True, evidence={k: f"(λ w tag. {v})" for k, v in calls.items()})
        comma = f"(known.{child}-found.ensures.model model.seedbed_python-parser-{grammar}-Follow-comma-con refl)"
        stop = "colon" if is_lambda else "rpar"
        last = f"(known.{child}.ensures.model model.Follow-{stop}-con refl)"
        arms = native_choices.descending(choice_evidence(child, last, comma))
        rule = ("parse_lambda_" if is_lambda else "parse_") + name
        paths(target, f"parser/{grammar}", rule, pattern_signature(rule).replace("NodeId", output),
              module, kind, prefix + "_slash_model", tuple(k for k in arms if k),
              MEMO_ARGS[:-1], recursive=True, evidence=arms)


def default_runs(target):
    for form, kind in (("with", "Required"), ("maybe", "Optional")):
        name = f"param_{form}_default"
        repeat_nodes(target, "parser/parameter", "repeat_" + name, "parse_" + name,
                     "DefaultRun", kind.lower() + "_run", variant=kind, sequence="PairSequence")


def lambda_runs(target):
    source = (link.RATTLE / "linked/DefaultRun.antt").read_text()
    source = link.replace_once(source, "from ml.SeedbedPython.FunsPart021 use", """from ml.Proofs.Parser.LambdaTotal use seedbed_python-parser-lambda-repeat-param_with_default-eq_def as with_start,
    seedbed_python-parser-lambda-repeat-param_maybe_default-eq_def as maybe_start
from ml.SeedbedPython.FunsPart023 use""")
    source = link.replace_once(source, "from ml.SeedbedPython.FunsPart022 use", "from ml.SeedbedPython.FunsPart023 use")
    source = link.replace_once(source, "closed-efc9ad9089e5 as run_code", "closed-186fa6e5b6bc as run_code")
    source = link.replace_once(source, "ParameterDefault use Output, Input, MaybeInput", """ParameterDefault use Output
from Rattle.seedbed_python.specs.LambdaDefault use Input, MaybeInput""")
    source = source.replace("parser-parameter-", "parser-lambda-")
    for form, kind in (("with", "required"), ("maybe", "optional")):
        source = source.replace(f"parse-param_{form}_default", f"parse-lambda-param_{form}_default")
        source = link.replace_once(source, f"{form}_loop, refl,",
                                   f"{form}_loop,\n    (λ j src s d q. {form}_start src s d q j),")
        source = source.replace(f"_{kind}_run", f"_lambda_{kind}_run")
        name = f"param_{form}_default"
        repeat_nodes(target, "parser/lambda", "repeat_" + name, "parse_lambda_" + name,
                     "LambdaRun", f"lambda_{kind}_run", variant=kind.title(), sequence="PairSequence")
    (target / "specs/LambdaRun.antt").write_text(source)


def parameter_run(target):
    repeat_nodes(target, "parser/parameter", "repeat_param_no_default", "parse_param_no_default",
                 "ParameterRun", "plain_run")


def parameter_defaults(target, *, is_lambda=False):
    def checked(missing, field):
        test = "known.follows.result, grind only (tag, known.follows.ensures.model)"
        if missing:
            return f"(λ y value. ({test}, grind default_tactic, grind default_tactic))"
        return f"""(λ y value. ({test}, (λ yes. (known.{field}.result,
            grind only (same, value, known.{field}.ensures.model), λ pair eq. (grind default_tactic))),
            grind default_tactic))"""

    def signature(name):
        return pattern_signature(name).replace("NodeId", "NameDefaultPair")

    second = """(λ x same. (known.borrow-parse_default.new, known.parse_default-found.result,
        known.parse_default-found.ensures.edge, """
    required = {}
    for path, outcome in hit_outcomes({p: checked(p, "name_default_pair-pair")
                                       for p in ("-then-not-follows", "")}, repeat=True).items():
        required["-else-found-2" if path == "-else-found" else path] = second + outcome + "))"
    possible = {"-in_err-found-2": required["-in_err-found-2"]}
    for path in ("-then-not-follows", ""):
        possible[path] = second + """inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
            (known.match-found-2.value-field-0, known.match-found-2.value-field-1,
            elim known.match-found-2.branch [
              | inl way ↦ grind only (way.in-Some-found.is, way.value-field-0-is, way.value-field-1-is)
              | inr way ↦ grind only (way.in-None-found.is, way.value-field-0-is, way.value-field-1-is)
            ], """ + checked(path, "name_default_pair") + "))))"
    grammar = "lambda" if is_lambda else "parameter"
    module = "LambdaDefault" if is_lambda else "ParameterDefault"
    param = "parse_lambda_param" if is_lambda else "parse_param"
    stop = "colon" if is_lambda else "rpar"
    name_call = None
    if is_lambda:
        name_call = """(λ _ src s p d _ same pos n.
            known.parse_lambda_param-found.ensures.model src s p d same pos n)"""
    for suffix, child, model, proof, wrapper, close, tail in (
        ("with_default", "param_default_then", "Required", "default_then_model",
         "WithDefault", "with_default_model", required),
        ("maybe_default", "param_maybe_default_then", "Possible", "maybe_then_model",
         "MaybeDefault", "maybe_default_model", possible),
    ):
        header = signature(child).removeprefix("pub(super) ").replace("\n)", "\n    follow: Follow,\n)")
        calls = child_call(param, tail, name_call)
        if is_lambda:
            proof = "lambda_default_then" if model == "Required" else "lambda_maybe_then"
            close = "lambda_" + suffix
        paths(target, f"parser/{grammar}", child, header, module, model, proof, tuple(k for k in calls if k),
              (*MEMO_ARGS[:-1], "follow"), recursive=True, evidence={k: f"(λ w tag. {v})" for k, v in calls.items()})
        comma = f"(known.{child}-found.ensures.model model.seedbed_python-parser-{grammar}-Follow-comma-con refl)"
        last = f"(known.{child}.ensures.model model.Follow-{stop}-con refl)"
        arms = native_choices.descending(choice_evidence(child, last, comma))
        rule = param + "_" + suffix
        paths(target, f"parser/{grammar}", rule, signature(rule), module, wrapper, close,
              tuple(k for k in arms if k), MEMO_ARGS[:-1], recursive=True, evidence=arms)


def parameter_follow(target):
    file = "parser/parameter"
    module = "ParameterFollow"
    args = MEMO_ARGS[:-1]
    paths(target, file, "width", "fn width(self) -> usize", module, "Width", "parameter_width_model", (),
          ("self",), owner="Follow", evidence="""(elim known.match-self.branch [
        | inl way ↦ (_, way.in-Comma.is, way.value-is)
        | inr way ↦ (_, way.in-Rpar.is, way.value-is) ])""")
    checked = """(λ x same. (known.follows.result, grind only (tag, known.follows.ensures.model),
        grind default_tactic, grind default_tactic))"""
    for child, suffix, model, proof, wrapper, close in (
        ("param_then", "", "Then", "parameter_then_model", "Plain", "no_default_model"),
        ("star_param_then", "_star_annotation", "StarThen", "star_then_model", "Starred", "star_no_default_model"),
    ):
        header = pattern_signature(child).removeprefix("pub(super) ").replace("\n)", "\n    follow: Follow,\n)")
        calls = child_call("parse_param" + suffix, dict.fromkeys(("-then-not-follows", ""), checked))
        paths(target, file, child, header, module, model, proof, tuple(k for k in calls if k), (*args, "follow"),
              recursive=True, evidence={k: f"(λ w tag. {v})" for k, v in calls.items()})
        comma = f"(known.{child}-found.ensures.model model.seedbed_python-parser-parameter-Follow-comma-con refl)"
        rpar = f"(known.{child}.ensures.model model.Follow-rpar-con refl)"
        arms = native_choices.descending(choice_evidence(child, rpar, comma))
        rule = "parse_param_no_default" + suffix
        paths(target, file, rule, pattern_signature(rule), module, wrapper, close, tuple(k for k in arms if k),
              args, recursive=True, evidence=arms)
    kwds = native_choices.descending({"-then-not-at": "inr (grind default_tactic)",
                                      "": "inl (grind default_tactic, known.parse_param_no_default.ensures.model)"})
    paths(target, file, "parse_kwds", pattern_signature("parse_kwds"), module, "Keywords", "kw_parameter_model",
          tuple(k for k in kwds if k), args, recursive=True, evidence=kwds)


def parameter_names(target):
    def build(child):
        return f"""(λ x eq. (grind only (pos, known.at.ensures.bound, known.if-not-at.is,
            known.{child}-found.ensures.frame.0), grind only (pos, eq, known.add_annotated_arg.ensures.model)))"""

    first = """(known.borrow-parse_annotation.new, known.parse_annotation-found.result,
        known.parse_annotation-found.ensures.edge, """
    plain = {
        "-in_err-found": first + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))",
        "": first + """inr (known.in_ok-found.field-0, known.in_ok-found.is,
            (known.match-found.value-field-0, known.match-found.value-field-1,
            elim known.match-found.branch [
              | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
              | inr way ↦ grind only (way.in-None.is, way.value-field-0-is, way.value-field-1-is)
            ], """ + build("parse_annotation") + ")))",
    }
    star = child_call("parse_star_annotation", build("parse_star_annotation"),
                      "known.parse_star_annotation-found.ensures.edge")
    for rule, model, proof, calls in (
        ("parse_param", "Plain", "parameter_name_model", plain),
        ("parse_param_star_annotation", "Star", "star_annotation_model", star),
    ):
        arms = {"-then-not-at": "(λ p pos. inr (grind default_tactic))"}
        arms.update({k: f"(λ p pos. inl (grind default_tactic, {term}))" for k, term in calls.items()})
        cases = native_choices.descending(arms)
        paths(target, "parser/parameter", rule, pattern_signature(rule), "ParameterName", model, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases)


def function_header(target):
    header = pattern_signature("function_with_decorators").removeprefix("pub(super) ").replace(
        ") ->", "    decorators: &[NodeId],\n) ->")
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.FunctionHeader use pack_header\n" + lib.read_text())
    cursor = """known.at-is_async.result known.if-is_async.def known.at-is_async.ensures.value
        (elim known.if-is_async.branch [
          | inl way ↦ grind default_tactic
          | inr way ↦ grind default_tactic
        ]) """
    first = """(known.borrow-parse_type_params.new, known.parse_type_params-found.result,
        known.parse_type_params-found.ensures.parameters, """
    error = first + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))"
    success = first + """inr (known.in_ok-found.field-0, known.in_ok-found.is,
        (known.match-found.value-field-0, known.match-found.value-field-1,
         elim known.match-found.branch [
           | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
           | inr way ↦ grind default_tactic
         ], λ types params. pack_header (layers.lines level) t types v p known.element-value.value
            (grind only (known.element-value.is, known.deref.ensures.value, token)) params dec start
            (known.function_parameters.ensures.action level))))"""
    cases = {"-then-not-at": cursor + "(λ v dec p start. (grind default_tactic))"}
    for path, tail in (("-in_err-found", error), ("", success)):
        cases[path] = cursor + f"(λ v dec p start. ((λ _ t token. {tail}), grind default_tactic))"
    paths(target, "parser/definition", "function_with_decorators", header, "FunctionHeader", "Parse",
          "function_header_model", tuple(k for k in cases if k), (*MEMO_ARGS[:-1], "decorators.now"),
          recursive=True, label="action", domain="lines", evidence=cases)


def function_parameters(target):
    header = """fn function_parameters(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    decorators: &[NodeId],
    head: FunctionHead,
) -> Step<NodeId>"""
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.FunctionParameters use pack_parameters\n" + lib.read_text())
    first = """(λ v a dec eq. inl (grind default_tactic, λ p start.
        (known.borrow-parse_params.new, known.parse_params-found.result, known.parse_params-found.ensures.model, """
    params = first + """inr (known.in_ok-found.field-0, known.in_ok-found.is,
        (known.match-found.value-field-0, known.match-found.value-field-1,
         elim known.match-found.branch [
           | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
           | inr way ↦ grind default_tactic
         ], λ y args. """
    cases = {
        "-then-not-at": "(λ v a dec eq. inr (grind default_tactic))",
        "-in_err-found": first + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))))",
        "-then-not-at-2": params + "inr (grind default_tactic))))))",
        "": params + """inl (grind default_tactic, pack_parameters (layers.lines level) a v p y eq dec start args
            (known.function_tail.ensures.action level)))))))""",
    }
    paths(target, "parser/definition", "function_parameters", header, "FunctionParameters", "Parameters",
          "function_parameters_model", tuple(k for k in cases if k),
          ("source.now", "state.old", "state.new", "budget", "decorators.now", "head"),
          recursive=True, label="action", domain="lines", evidence=cases)


def function_tail(target):
    header = """fn function_tail(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    decorators: &[NodeId],
    head: FunctionHead,
) -> Step<NodeId>"""
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.FunctionTail use pack_function\n" + lib.read_text())
    first = """(λ v a dec eq. (known.borrow-function_returns.new, known.function_returns-found.result,
        known.function_returns-found.ensures.edge, """
    arrow = first + """inr (known.in_ok-found.field-0, known.in_ok-found.is,
        (known.match-found.value-field-0, known.match-found.value-field-1,
         elim known.match-found.branch [
           | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
           | inr way ↦ grind only (way.in-None.is, way.value-field-0-is, way.value-field-1-is)
         ], λ y ann. """
    comment = arrow + """inl (grind default_tactic, (known.borrow-parse_func_type_comment.new,
        known.parse_func_type_comment-found.result, known.parse_func_type_comment-found.ensures.model, """
    cases = {
        "-in_err-found": first + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)))",
        "-then-not-at": arrow + "inr (grind default_tactic)))))",
        "-in_err-found-2": comment + """inl (known.in_err-found-2.field-0,
            known.in_err-found-2.is, refl, known.end-state)))))))""",
    }
    block = comment + """inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
        known.match-found-2.body_start, elim known.match-found-2.branch [
          | inl way ↦ grind only (way.in-Some-found.is, way.body_start-is)
          | inr way ↦ grind default_tactic
        ], (known.borrow-parse_block.new, known.parse_block-found.result,
            known.parse_block-found.ensures.action level, """
    finish = "(λ z items. pack_function a v y z eq dec ann items known.finish_function.ensures.model)"
    for path, outcome in hit_outcomes(finish, repeat=True, hit="in-Some-found-2").items():
        outcome = outcome.replace("in_err-found-2", "in_err-found-3")
        cases[path.replace("in_err-found-2", "in_err-found-3")] = block + outcome + "))))))))"
    paths(target, "parser/definition", "function_tail", header, "FunctionTail", "Tail", "function_tail_model",
          tuple(k for k in cases if k), ("source.now", "state.old", "state.new", "budget", "decorators.now", "head"),
          recursive=True, label="action", domain="lines", evidence=cases)


def function_finish(target):
    header = """fn finish_function(
    state: &mut Parser,
    parts: &FunctionParts,
    decorators: &[NodeId],
    span: (usize, usize),
    empty_at: usize,
) -> Step<NodeId>"""
    fields = (("body", "parts.body"), ("decorator_list", "decorators"), ("type_params", "parts.type_params"))
    select = native_actions.select("if-is_async", "if-is_async", "if-is_async")
    stores = native_actions.allocations(fields, select, "known.match-params.state")
    cases = {"-in_err-args": """(None, known.in-None.is, (known.borrow-empty_arguments.new,
        Err known.in_err-args.field-0, grind only (known.empty_arguments-args.ensures.model,
        known.in_err-args.is), (refl, known.end-state)))"""}
    for path, tail in stores.items():
        cases[path] = f"""(known.args.parts.now.params, refl,
            (known.match-params.state, Ok known.match-params.args,
             elim known.match-params.branch [
               | inl way ↦ grind only (way.in-Some.is, way.args-is, way.state-is)
               | inr way ↦ grind only (way.in-None.is, way.args-is, way.state-is,
                    way.empty_arguments-args.ensures.model, way.in_ok-args.is)
             ], {tail}))"""
    paths(target, "parser/definition", "finish_function", header, "FunctionFinish", "Finish",
          "finish_function_model", tuple(k for k in cases if k),
          ("state.old", "state.new", "parts.now", "decorators.now", "span", "empty_at"), evidence=cases)


def definitions(target):
    lib = target / "proofs/Lib.antt"
    lib.write_text("use Rattle.seedbed_python.specs.Definitions as definitions\n" + lib.read_text())
    for kind in ("function", "class"):
        definition(target, kind)


def definition(target, kind):
    raw = native_choices.descending({"": f"""known.{kind}_with_decorators.ensures.action level definitions.empty_slice
        (grind only (known.new.ensures.value, known.deref.ensures.value, definitions.blank))"""})
    head = """(known.borrow-parse_decorators.new, known.parse_decorators-found.result,
        known.parse_decorators-found.ensures.action, """
    calls = {
        "-in_err-found": head + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))",
        "-else-found": head + f"""inr (inl (grind only (known.in_ok-found.is, known.in-None.is),
            known.parse_{kind}_def_raw.ensures.action level)))""",
    }
    child = f"""known.{kind}_with_decorators.ensures.action level (definitions.borrow x)
        (grind only (known.deref.ensures.value, eq, definitions.borrowed x))"""
    for path, tail in native_choices.descending({"": child}).items():
        term = tail.replace("known.in_ok-budget.", "known.in_ok-budget-2.")
        calls[path + "-2" if path else ""] = head + f"""inr (inr (known.in-Some.field-0,
            grind only (known.in_ok-found.is, known.in-Some.is), λ x eq. {term})))"""
    title = kind.title()
    for fn, model, proof, cases in (
        (f"parse_{kind}_def_raw", "Raw" + title, f"{kind}_raw_model", raw),
        (f"parse_{kind}_def", title, f"{kind}_def_model", native_choices.descending(calls)),
    ):
        paths(target, "parser/definition", fn, pattern_signature(fn), "Definitions", model, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
              label="action", domain="lines", evidence=cases)


def class_header(target):
    header = pattern_signature("class_with_decorators").removeprefix("pub(super) ").replace(
        ") ->", "    decorators: &[NodeId],\n) ->")
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.ClassHeader use pack_class\n" + lib.read_text())
    finish = """(λ nodes body. pack_class t types x nodes v p known.element-value.value
        (grind only (known.element-value.is, known.deref.ensures.value, token)) params bases body dec start
        known.finish_class.ensures.model)"""
    tail = {"-then-not-at-2": "inr (grind default_tactic)"}
    for path, outcome in hit_outcomes(finish, repeat=True, hit="in-Some-found-2").items():
        outcome = outcome.replace("in_err-found-2", "in_err-found-3")
        tail[path.replace("in_err-found-2", "in_err-found-3")] = f"""inl (grind default_tactic,
            (known.borrow-parse_block.new, known.parse_block-found.result,
             known.parse_block-found.ensures.action level, {outcome}))"""
    for child, proof, index, field, args in (
        ("class_arguments", "model f", "-2", "-found", "x bases"),
        ("parse_type_params", "parameters", "", "", "types params"),
    ):
        begin = f"""(known.borrow-{child}.new, known.{child}-found.result,
            known.{child}-found.ensures.{proof}, """
        err = "in_err-found" + index
        split = f"""inr (known.in_ok-found{index}.field-0, known.in_ok-found{index}.is,
            (known.match-found{index}.value-field-0, known.match-found{index}.value-field-1,
            elim known.match-found{index}.branch [
              | inl way ↦ grind only (way.in-Some{field}.is, way.value-field-0-is, way.value-field-1-is)
              | inr way ↦ grind default_tactic
            ], λ {args}. """
        tail = {"-" + err: begin + f"inl (known.{err}.field-0, known.{err}.is, refl, known.end-state))"} | {
            path: begin + split + term + ")))" for path, term in tail.items()
        }
    cases = {"-then-not-at": "(λ f v dec p start. (grind default_tactic))"}
    for path, term in tail.items():
        cases[path] = f"(λ f v dec p start. ((λ _ t token. {term}), grind default_tactic))"
    paths(target, "parser/definition", "class_with_decorators", header, "ClassHeader", "Parse",
          "class_header_model", tuple(k for k in cases if k), (*MEMO_ARGS[:-1], "decorators.now"),
          recursive=True, label="action", domain="lines", evidence=cases)


def class_arguments(target):
    header = pattern_signature("class_arguments").removeprefix("pub(super) ").replace("NodeId", "ClassArguments")
    first = """inl (grind default_tactic, (known.borrow-parse_arguments.new, known.parse_arguments-found.result,
        known.parse_arguments-found.ensures.model f, """
    cases = {
        "-then-not-at": "inr (grind default_tactic)",
        "-in_err-found": first + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)))",
    }
    for path, tail in (
        ("-then-not-at-2", "inr (grind default_tactic)"),
        ("", """inl (grind default_tactic, known.class_arguments_of.result,
                grind only (eq, known.class_arguments_of.ensures.model), grind default_tactic)"""),
    ):
        cases[path] = first + f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            (known.match-found.value-field-0, known.match-found.value-field-1,
            elim known.match-found.branch [
              | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
              | inr way ↦ grind default_tactic
            ], λ x eq. (known.end-state, {tail})))))"""
    paths(target, "parser/definition", "class_arguments", header, "ClassArguments", "Parse",
          "class_arguments_model", tuple(k for k in cases if k), MEMO_ARGS[:-1],
          recursive=True, evidence=expression_depth(cases))


def call_arguments(target):
    tail = dict.fromkeys(("-then-not-at", ""), """(λ x eq. (known.optional-end.result,
        known.optional-end.ensures.model, known.end-state, grind default_tactic, grind default_tactic))""")
    child = child_call("parse_args", tail, "known.parse_args-found.ensures.model f")
    cases = {"-then-at": "inl (grind default_tactic)"}
    for path, term in native_choices.descending(child).items():
        cases[path] = f"inr (grind default_tactic, {term})"
    paths(target, "parser/expression", "parse_arguments", argument_signature("parse_arguments"),
          "CallArguments", "Parse", "call_arguments_model", tuple(k for k in cases if k), MEMO_ARGS[:-1],
          recursive=True, evidence=expression_depth(cases))


def positional_arguments(target):
    lib = target / "proofs/Lib.antt"
    use = """from ml.SeedbedPython.Types use Separated-comma_argument-con as arg_tag
from Rattle.seedbed_python.specs.IndexedItems use arguments as arg_items
"""
    lib.write_text(use + lib.read_text())
    loop = """(λ x node. (known.first_item.result, known.borrow-repeat_separated.new,
        known.repeat_separated-sequence.result, grind only (node, known.first_item.ensures.model),
        known.repeat_separated-sequence.ensures.items arg_tag refl arg_items f, """
    head = loop + """inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is,
        (known.trailing_keywords-found.result, known.trailing_keywords-found.ensures.model f, """
    rest = {
        "-in_err-sequence": loop + """inl (known.in_err-sequence.field-0, known.in_err-sequence.is,
            refl, known.end-state)))""",
        "-in_err-found-2": head + "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl, refl)))))",
        "": head + """elim known.match-found-2.branch [
          | inl way ↦ inr (inr (way.in-Some-found.field-0,
              grind only (known.in_ok-found-2.is, way.in-Some-found.is),
              (way.seq_extend.result, grind only (way.seq_extend.ensures.model, way.deref.ensures.value),
               grind only (way.value-is, way.matched.ensures.value))))
          | inr way ↦ inr (inl (grind only (known.in_ok-found-2.is, way.in-None-found.is),
              grind only (way.value-is, way.new.ensures.value, way.matched-in-None.ensures.value)))
        ]))))""",
    }
    positional = child_call("argument_item", rest, "known.argument_item-found.ensures.argument f")
    choice = choice_evidence("positional_arguments", "(known.parse_kwargs.ensures.model f)",
                             "known.positional_arguments-found.ensures.model f")
    for rule, model, proof, cases in (
        ("positional_arguments", "Positional", "positional_model", positional),
        ("parse_args", "Args", "parse_args_model", native_choices.descending(choice)),
    ):
        paths(target, "parser/argument", rule, argument_signature(rule), "PositionalArguments", model, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=expression_depth(cases))


def keyword_choice(target):
    lib = target / "proofs/Lib.antt"
    use = """from ml.SeedbedPython.Types use KeywordItem-or_starred-con as first_group,
    KeywordItem-or_double_starred-con as second_group
"""
    lib.write_text(use + lib.read_text())
    head = """(known.borrow-keyword_gather.new, known.keyword_gather-found.result,
        known.keyword_gather-found.ensures.model first_group refl f, """
    branches = {
        "-in_err-found": head + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))",
        "-else-found": head + "inr (inl (grind default_tactic, known.keywords_only.ensures.model second_group refl f)))",
        "": head + "inr (inr (known.in-Some.field-0, grind default_tactic, known.double_starred_after.ensures.model f)))",
    }
    parse = depth_evidence("starred_then_double_starred", "known.starred_then_double_starred.ensures.model f")
    tail = {"-then-not-at": "inr (grind default_tactic)",
            "": "inl (grind default_tactic, known.parse_kwargs.ensures.model f)"}
    for name, result, proof, cases in (
        ("starred_then_double_starred", "Choice", "keyword_groups_model", branches),
        ("parse_kwargs", "Parse", "kwargs_model", parse),
        ("trailing_keywords", "Trailing", "trailing_keywords_model", tail),
    ):
        paths(target, "parser/argument", name, argument_signature(name), "KeywordChoice", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=expression_depth(cases))


def keyword_tail(target):
    header = """fn double_starred_after(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    first: Hit<KeywordGather>,
) -> Step<(Vec<NodeId>, Vec<NodeId>)>"""
    lib = target / "proofs/Lib.antt"
    use = "from ml.SeedbedPython.Types use KeywordItem-or_double_starred-con as double_tag\n"
    lib.write_text(use + lib.read_text())
    head = """(λ f. inr (grind only (known.at.ensures.value, known.if-not-at.is),
        known.keyword_gather-found.result, known.keyword_gather-found.ensures.model double_tag refl f, """
    cases = {
        "-then-not-at": "(λ f. inl (grind default_tactic, known.matched.ensures.value, known.end-state))",
        "-in_err-found": head + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, refl)))",
        "-else-found": head + "inr (inl (grind default_tactic, known.matched-else-found.ensures.value))))",
        "": head + """inr (inr (known.in-Some.field-0, grind default_tactic,
            (known.seq_extend-starred.result, known.seq_extend-keywords.result,
             grind only (known.deref.ensures.value, known.seq_extend-starred.ensures.model),
             grind only (known.deref-2.ensures.value, known.seq_extend-keywords.ensures.model),
             known.matched-2.ensures.value)))))""",
    }
    paths(target, "parser/argument", "double_starred_after", header, "KeywordTail", "After",
          "double_after_model", tuple(k for k in cases if k), ("source.now", "state.old", "state.new", "budget", "first"),
          recursive=True, evidence=cases)


def keyword_gather(target):
    def signature(name, result):
        return pattern_signature(name).removeprefix("pub(super) ").replace("NodeId", result).replace(
            ") ->", "    which: KeywordItem,\n) ->")

    args = (*MEMO_ARGS[:-1], "which")
    head = """(λ x node. (known.add_keyword_item-sequence.result, known.repeat_keywords-sequence.result,
        grind only (pos, node, known.new.ensures.value, known.new-2.ensures.value,
            known.add_keyword_item-sequence.ensures.model),
        known.add_keyword_item-sequence.ensures.progress,
        grind only (tag, known.repeat_keywords-sequence.ensures.model), """
    rest = {
        "-in_err-sequence": head + "inl (known.in_err-sequence.field-0, known.in_err-sequence.is, refl)))",
        "": head + "inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is, known.matched.ensures.value)))",
    }
    call = child_call("keyword_item", rest, "known.keyword_item-found.ensures.argument k tag f")
    paths(target, "parser/argument", "keyword_gather", signature("keyword_gather", "KeywordGather"),
          "KeywordGather", "Read", "keyword_gather_model", tuple(k for k in call if k), args, recursive=True,
          evidence={k: f"(λ k tag f p pos. {term})" for k, term in call.items()})

    read = """(λ k tag f. (known.args.state.new, known.keyword_gather-found.result,
        known.keyword_gather-found.ensures.model k tag f, """
    cases = {
        "-in_err-found": read + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, refl)))",
        "": read + """elim known.match-found.branch [
          | inl way ↦ inr (inr (way.in-Some.field-0, grind default_tactic,
              (λ q eq. (grind only (eq, way.value-is, way.matched.ensures.value), refl))))
          | inr way ↦ inr (inl (grind default_tactic, (grind default_tactic)))
        ]))""",
    }
    paths(target, "parser/argument", "keywords_only", signature("keywords_only", "(Vec<NodeId>, Vec<NodeId>)"),
          "KeywordGather", "Only", "keywords_only_model", ("-in_err-found",), args, recursive=True, evidence=cases)


def keyword_loop(target):
    add = """fn add_keyword_item(
    state: &Parser,
    sequence: KeywordGather,
    item_pos: usize,
    value: NodeId,
    end: usize,
) -> KeywordGather"""
    paths(target, "parser/argument", "add_keyword_item", add, "KeywordLoop", "Add", "add_keyword_model",
          (), ("state.now", "sequence", "item_pos", "value", "end"), evidence="(grind default_tactic)")
    signature = """fn repeat_keywords(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    which: KeywordItem,
    sequence: KeywordGather,
) -> Result<KeywordGather, ParseError>"""
    args = ("source.now", "state.old", "budget", "which", "sequence")
    ensure_model(target, "parser/argument", signature, "KeywordLoop", "Repeat", (*args, "state.new"), recursive=True)
    module = "Rattle.seedbed_python.specs.KeywordLoop"
    inv = target / "proofs/Invariants.antt"
    old = """parser-argument-repeat_keywords = record {
  loop-found = λ now. Preserves now.args.state.old now.state.old;"""
    initial = " ".join(f"now.args.{arg}" for arg in args)
    new = old[:-1] + f" ×\n      TrackWords {initial} now.state.old now.sequence;"
    inv.write_text(f"from {module} use Track as TrackWords\n" + link.replace_once(inv.read_text(), old, new))
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    call = """known.loop-found.state known.loop-found.sequence
    known.borrow-comma_keyword_item.new known.comma_keyword_item-found.result
    known.loop-found.invariant.1 known.comma_keyword_item-found.ensures.argument"""
    end = f"end_keywords {inputs} known.args.state.new _\n    {call}"
    proofs = {
        "loop-found-init": f"(grind default_tactic, begin_keywords {inputs})",
        "loop-found-preserved": f"""(grind only (known.loop-found.invariant.0,
    known.comma_keyword_item-found.ensures.frame), keep_keyword {inputs}
    {call} known.in-Some.field-0 known.add_keyword_item-sequence.result
    (grind only (known.in_ok-found.is, known.in-Some.is)) known.if-end-end.is
    (grind only (known.if-end-end.is, known.ranges-found-field-0-end.value, known.wide_words.address_space))
    known.add_keyword_item-sequence.ensures.progress
    (grind only (known.item_pos.is, known.add_keyword_item-sequence.ensures.model)))""",
        "returns-in_err-found-clause-model": f"""{end}
    (λ _. inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
        "returns-clause-model": f"""{end}
    (λ _. inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, inl (way.if-end-end.is, (refl, known.end-state)))
      | inr way ↦ inl (grind default_tactic, (refl, known.end-state))
    ]))""",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = f"from {module} use begin_keywords, keep_keyword, end_keywords\n"
    text = link.replace_once(lib.read_text(), needs, use + needs)
    for ending, proof in proofs.items():
        goal = f"parser-argument-repeat_keywords-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def keyword_arguments(target):
    header = "fn named_keyword(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    finish = """(known.element-value.value, grind only (known.element-value.is, known.deref.ensures.value),
            known.finish.ensures.model)"""
    named = {"-then-not-at": "(λ _. grind default_tactic)"}
    for path, proof in child_call("parse_expression", finish,
                                  "(known.parse_expression-found.ensures.expr arg.0 arg.1)").items():
        named[path] = f"(λ ready. ((λ starts. let arg = ready starts in {proof}), grind default_tactic))"
    paths(target, "parser/argument", "named_keyword", header, "KeywordArgument", "Named", "named_keyword_model",
          tuple(k for k in named if k), MEMO_ARGS[:-1], recursive=True, label="argument", evidence=named)

    first = "known.named_keyword-found.ensures.argument"
    star = choice_evidence("named_keyword", "(known.parse_starred_expression.ensures.slice n)", first)
    double = choice_evidence("named_keyword", "", first)
    tail = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for path, outcome in hit_outcomes("known.finish.ensures.model", repeat=True).items():
        tail[path] = f"""(λ ready. inl (grind default_tactic, (known.borrow-parse_expression.new,
            known.parse_expression-found.result, (let arg = ready (grind default_tactic) in
            known.parse_expression-found.ensures.expr arg.0 arg.1), {outcome})))"""
    for path, body in tail.items():
        double[path] = choice_evidence("named_keyword", body, first)[""]
    for fn, model, proof, branches in (
        ("parse_kwarg_or_starred", "Single", "or_starred_model",
         {k: f"(λ n. {v})" for k, v in native_choices.descending(star).items()}),
        ("parse_kwarg_or_double_starred", "Double", "or_double_model", native_choices.descending(double)),
    ):
        paths(target, "parser/argument", fn, pattern_signature(fn), "KeywordArgument", model, proof,
              tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="argument", evidence=branches)

    def signature(name):
        return pattern_signature(name).removeprefix("pub(super) ").replace(") ->", "    which: KeywordItem,\n) ->")

    args = (*MEMO_ARGS[:-1], "which")
    arms = [f"(_, _, way.in-{arm}.is, way.value-is, way.parse_kwarg_or_{form}.ensures.argument)"
            for arm, form in (("OrStarred", "starred"), ("OrDoubleStarred", "double_starred"))]
    paths(target, "parser/argument", "keyword_item", signature("keyword_item"), "KeywordArgument", "Item",
          "keyword_item_model", (), args, recursive=True, label="argument", evidence=native_rules.branches(arms, "which"))
    paths(target, "parser/argument", "comma_keyword_item", signature("comma_keyword_item"), "KeywordArgument", "Comma",
          "comma_keyword_model", ("-then-not-at",), args, recursive=True, label="argument", evidence={
              "-then-not-at": "(λ k tag n. inr (grind default_tactic))",
              "": "(λ k tag n. inl (grind default_tactic, known.keyword_item.ensures.argument k tag n))",
          })


def argument_items(target):
    def fallback(first, fact, second, call):
        head = f"known.{first}-found.ensures.{fact}"
        cases = choice_evidence(first, "", head)
        outcomes = hit_outcomes(dict.fromkeys(("-then-at", ""), "(grind default_tactic)"), repeat=True)
        for path, end in outcomes.items():
            tail = f"""(λ ready. (known.borrow-{second}.new, known.{second}-found.result,
                (known.{second}-found.ensures.{call}), {end}))"""
            cases[path] = choice_evidence(first, tail, head)[""]
        return cases

    plain = fallback("parse_assignment_expression", "named", "parse_expression", "expr ready.0 ready.1")
    item = fallback("parse_starred_expression", "slice n", "named_or_plain_expression", "argument ready")
    item = {key: f"inr ({UNKEYED}, {term})" for key, term in item.items()}
    item["-then-keyword_argument"] = f"inl ({KEYED}, (known.no_match.ensures.value, known.end-state))"
    for name, result, proof, branches in (
        ("named_or_plain_expression", "Plain", "plain_argument_model", plain),
        ("argument_item", "Item", "argument_item_model", {k: f"(λ n. {v})" for k, v in item.items()}),
    ):
        header = pattern_signature(name)
        if name == "named_or_plain_expression":
            header = header.removeprefix("pub(super) ")
        paths(target, "parser/argument", name, header, "ArgumentItem", result, proof,
              tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="argument", evidence=branches)


def keyword_gate(target):
    paths(target, "parser/argument", "keyword_argument",
          "pub(super) fn keyword_argument(state: &Parser, pos: usize, budget: usize) -> bool",
          "KeywordGate", "Check", "keyword_gate_model", (), ("state.now", "pos", "budget"))


KEYED = "grind only (known.keyword_argument.ensures.model.0, known.if-keyword_argument.is)"
UNKEYED = "grind only (known.keyword_argument.ensures.model.0, known.if-keyword_argument.is)"


def named_expressions(target):
    keyword_gate(target)
    save = """(known.borrow-store_name.new, known.store_name-target.result,
            grind only (known.at.ensures.bound, known.if-not-at.is, known.parse_expression-found.ensures.frame.0),
            known.store_name-target.ensures.model, {})"""
    finish = {"-in_err-target": save.format("grind default_tactic"),
              "": save.format("grind only (known.in_ok-target.is, known.finish.ensures.model)")}
    cases = {"-then-not-at": "(λ _. grind default_tactic)"}
    for path, proof in child_call("parse_expression", finish,
                                  "(known.parse_expression-found.ensures.expr arg.0 arg.1)").items():
        cases[path] = f"(λ ready. ((λ starts. let arg = ready starts in {proof}), grind default_tactic))"
    element = choice_evidence("parse_assignment_expression", "known.expression_without_walrus.ensures.edge",
                              "known.parse_assignment_expression-found.ensures.named")
    star = choice_evidence("starred", "known.parse_named_expression.ensures.named", "known.starred-found.ensures.built")
    for name, result, proof, facts in (
        ("parse_assignment_expression", "Assignment", "assignment_model", native_choices.descending(cases)),
        ("genexp_element", "Element", "element_model", element),
        ("parse_named_expression", "Named", "named_expr_model", native_choices.descending(element)),
        ("parse_star_named_expression", "Starred", "star_model", native_choices.descending(star)),
    ):
        header = pattern_signature(name) if name.startswith("parse_") else native_atoms.signature(name)
        paths(target, "parser/expression", name, header, "NamedExpr", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="named")


def left_lookup(target, module, label, proof):
    paths(target, "parser", "left_recursive", memo_signature("left_recursive"), module, "Lookup", proof,
          (), MEMO_ARGS, recursive=True, witnesses=("memo_get.result", "memo_get.ensures.model"), label=label,
          evidence=f"""(elim known.after-match-memo_get.branch [
      | inl way ↦ inl (way.in-Unknown.is, grind only (way.value-is, way.grow.ensures.{label}))
      | inr way ↦ inr (grind only way.after-match-memo_get-2.branch, way.end-state,
          grind only (way.value-is, way.memo_found.ensures.value))
    ])""")


def whole_call(target, module, name, model, label, spec="WholeCalls", branches=("-in_err-budget",)):
    clause = f"parser-{module}-{name}-returns"
    paths(target, f"parser/{module}", name, pattern_signature(name), spec, model, f"{model.lower()}_whole",
          branches, MEMO_ARGS[:-1], recursive=True, label="whole",
          evidence={branch: f"({clause}{branch}-clause-{label} known)" for branch in (*branches, "")})


def whole_calls(target):
    for call in (("expression", "parse_primary", "Primary", "nested"),
                 ("target", "parse_t_primary", "Target", "growing"),
                 ("expression", "parse_bitwise_or", "Bitwise", "operand"),
                 ("expression", "parse_expression", "Expression", "expr")):
        whole_call(target, *call)


def whole_statements(target):
    whole_call(target, "statement", "parse_simple_stmt", "Simple", "action", "WholeStatements",
               ("-in_err-budget", "-then-budget-gt32"))


def target_entry(target):
    left_lookup(target, "TargetGrowth", "target", "left_target")
    pair = "(known.left_recursive.ensures.model, known.left_recursive.ensures.target)"
    paths(target, "parser/target", "parse_t_primary", pattern_signature("parse_t_primary"), "TargetGrowth", "Parse",
          "target_entry", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="growing",
          evidence=depth_evidence("left_recursive", pair))


def primary_entry(target):
    left_lookup(target, "IndexGrowth", "primary", "left_primary")
    pair = "(known.left_recursive.ensures.model, known.left_recursive.ensures.primary)"
    paths(target, "parser/expression", "parse_primary", pattern_signature("parse_primary"), "IndexGrowth", "Nested",
          "nested_primary", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="nested",
          evidence=depth_evidence("left_recursive", pair))


def atoms(target):
    native_atoms.atom(target, paths, pattern_signature, MEMO_ARGS[:-1], choice_evidence)
    header = memo_signature("first_round")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+(?:\s*\|\s*Memoized::\w+)*) =>", block)
    if len(arms) != 3 or arms[0] != "Memoized::Primary":
        raise ValueError("unexpected first round dispatch")
    child = dispatch_proof(arms, "Primary", "parse_atom", "display")
    paths(target, "parser", "first_round", header, "DisplayChoice", "Round", "display_round", (), MEMO_ARGS,
          recursive=True, label="display", evidence=f"({child})")


def followed(positive, state, success):
    test = "followed_by_lookahead"
    condition = "not-" + test if positive else test
    error = f"in_err-{test}"
    outcomes = ((f"-{error}", f"Err known.{error}.field-0"),
                (f"-then-{condition}", "Ok false" if positive else "Ok true"),
                ("", "Ok true" if positive else "Ok false"))
    tail = {}
    for branch, flag in outcomes:
        facts = f"known.{error}.is" if flag.startswith("Err") else f"known.in_ok-{test}.is, known.if-{condition}.is"
        last = "grind default_tactic" if branch else success
        tail[branch] = f"""({state}, {flag},
            grind only (known.{test}.ensures.model, {facts}), {last})"""
    return tail


def target_lookahead(target):
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, "from RattleGenerated.Prelude use true, false\n" + needs))
    tail = followed(True, "known.args.state.new", "grind default_tactic")
    body = child_call("parse_atom", tail, "(known.parse_atom-found.ensures.display ready)")
    name = "t_primary_atom"
    paths(target, "parser/target", name, pattern_signature(name), "TargetLookahead", "Atom", "target_primary_atom",
          tuple(k for k in body if k), MEMO_ARGS[:-1], recursive=True, label="target_base",
          evidence={k: f"(λ ready. {term})" for k, term in body.items()})
    header = memo_signature("first_round")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+(?:\s*\|\s*Memoized::\w+)*) =>", block)
    if len(arms) != 3 or arms[1] != "Memoized::TPrimary":
        raise ValueError("unexpected target dispatch")
    child = dispatch_proof(arms, "TPrimary", name, "target_base")
    paths(target, "parser", "first_round", header, "TargetLookahead", "Round", "target_first", (), MEMO_ARGS,
          recursive=True, label="target_base", evidence=f"({child})")


def target_member(target, positive, name, model, proof, module, label, tail):
    lookup = "whole ready" if positive else "growing n ready"
    binders = "ready" if positive else "n ready"
    body = child_call("parse_t_primary", tail, f"known.parse_t_primary-found.ensures.{lookup}")
    signature = pattern_signature(name).removeprefix("pub(super) ")
    if not positive:
        signature = signature.replace("\n)", "\n    ctx: ExprContext,\n)")
    args = MEMO_ARGS[:-1] if positive else (*MEMO_ARGS[:-1], "ctx")
    paths(target, "parser/target", name, signature, module, model, proof,
          tuple(k for k in body if k), args, recursive=True, label=label,
          evidence={k: f"(λ {binders}. {term})" for k, term in body.items()})


def target_attributes(target):
    finish = """(known.element-value.value, grind only (known.element-value.is, known.deref.ensures.value),
               known.finish.ensures.model)"""
    for positive, name, model, proof in (
        (True, "t_primary_attribute", "Primary", "primary_attribute"),
        (False, "attribute_target", "Target", "target_attribute"),
    ):
        tail = {"-then-not-at": "(grind default_tactic)"}
        for suffix, term in followed(positive, "known.borrow-followed_by_lookahead.new", finish).items():
            tail[suffix] = f"((λ _. {term}), grind default_tactic)"
        target_member(target, positive, name, model, proof, "TargetAttribute", "target_attr", tail)


def target_subscripts(target):
    for positive, name, model, proof in (
        (True, "t_primary_subscript", "Primary", "primary_subscript"),
        (False, "subscript_target", "Target", "target_subscript"),
    ):
        closed = {"-then-not-at-2": "inr (grind default_tactic)"}
        for suffix, term in followed(positive, "known.borrow-followed_by_lookahead.new", "known.finish.ensures.model").items():
            closed[suffix] = f"inl (grind default_tactic, {term})"
        target_member(target, positive, name, model, proof, "TargetSubscript", "target_sub", slice_tail(closed))


def target_final(target):
    paths(target, "parser/target", "bare_name", "fn bare_name(state: &Parser, pos: usize, budget: usize) -> bool",
          "BareName", "Check", "bare_model", (), ("state.now", "pos", "budget"))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    contexts = "from ml.SeedbedPython.Types use ExprContext-store-con as targetStore, ExprContext-del-con as targetDel\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, contexts + needs))
    attr, index = "attribute_target", "subscript_target"
    for name, result, proof, atom, ctx in (
        ("parse_single_subscript_attribute_target", "Single", "single_member", None, "targetStore"),
        ("target_with_star_atom_raw", "Write", "write_target", "parse_star_atom", "targetStore"),
        ("del_target_raw", "Remove", "remove_target", "parse_del_t_atom", "targetDel"),
    ):
        def attempt(child, fallback):
            label = "target_attr" if child == attr else "target_sub"
            return choice_evidence(child, fallback, f"known.{child}-found.ensures.{label} {ctx} refl n")

        if atom is None:
            actions = attempt(attr, f"known.{index}.ensures.target_sub {ctx} refl n")
            cases = {key: f"inr (grind default_tactic, {term})" for key, term in actions.items()}
            cases["-then-bare_name"] = ("inl (grind default_tactic, "
                                        "(known.no_match.ensures.value, known.end-state))")
            cases = native_choices.descending(cases)
        else:
            cases = native_choices.ordered((attr, index, atom), attempt, f"known.{atom}.ensures.target_atom n")
        paths(target, "parser/target", name, pattern_signature(name), "TargetFinal", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="final_target",
              evidence={k: f"(λ n. {term})" for k, term in cases.items()})


def target_memo(target):
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    rules = (("TargetWithStarAtom", "target_with_star_atom_raw", "Store", "store_entry"),
             ("DelTarget", "del_target_raw", "Delete", "delete_entry"),
             ("StarTarget", "star_target_raw", "Star", "star_target_entry"))
    if len(arms) != 14 or any(arms.count(f"Memoized::{key}") != 1 for key, *_ in rules):
        raise ValueError("unexpected target memo dispatch")
    proofs = [dispatch_proof(arms, key, raw, "final_target") for key, raw, *_ in rules]
    paths(target, "parser", "memo_dispatch", header, "TargetMemo", "Dispatch", "dispatch_targets", (), MEMO_ARGS,
          recursive=True, label="targets", evidence=f"({', '.join(proofs)})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "TargetMemo", "Lookup", "lookup_targets",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="targets", evidence=memo_evidence("targets"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    for slot, (_, raw, result, proof) in enumerate(rules):
        name = "parse_" + raw.removesuffix("_raw")
        child = f"(known.memoized.ensures.targets f).{slot} refl"
        cases = depth_evidence("memoized", child)
        if name == "parse_star_target":
            cases = bypass_evidence("known.parse_star_atom.ensures.target_atom f", child.removesuffix(" refl"),
                                    "-then-bare_name")
        paths(target, "parser/target", name, pattern_signature(name), "TargetMemo", result, proof,
              tuple(key for key in cases if key), MEMO_ARGS[:-1], recursive=True, label="targets",
              evidence=expression_depth(cases))


def starred_targets(target):
    first = "grind only (known.at.ensures.value, known.if-not-at.is)"
    second = "grind only (known.at-else-not-at.ensures.value, known.if-at.is)"
    tail = child_call("parse_star_target", "known.finish.ensures.model",
                      f"known.parse_star_target-found.ensures.targets n (ready ({first}) ({second}))")
    cases = {k: f"(λ n ready. inl ({first}, inr ({second}, {term})))" for k, term in tail.items()}
    cases["-then-at"] = """(λ n ready. elim known.after-if-not-at-2.branch [
        | inl way ↦ inr (grind only (known.at.ensures.value, way.if-not-at.is), grind default_tactic,
                         grind default_tactic)
        | inr way ↦ inl (grind only (known.at.ensures.value, way.if-not-at.is),
            inl (grind only (way.at-else-not-at.ensures.value, way.if-at.is),
                 (grind default_tactic, grind default_tactic)))
    ])"""
    name = "starred_target"
    paths(target, "parser/target", name, native_atoms.signature(name), "StarredTarget", "Marked", "starred_target",
          tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="marked", evidence=cases)
    choice = choice_evidence(name, "known.parse_target_with_star_atom.ensures.targets f",
                             "known.starred_target-found.ensures.marked f")
    paths(target, "parser/target", "star_target_raw", pattern_signature("star_target_raw"), "StarredTarget", "Raw",
          "star_target_choice", ("-in_err-found", "-in-Some"), MEMO_ARGS[:-1], recursive=True,
          label="final_target", evidence=expression_depth(choice))


def dotted_names(target):
    growth_loop(target)
    paths(target, "parser", "left_recursive", memo_signature("left_recursive"), "Dotted", "Left", "left_model",
          (), MEMO_ARGS, recursive=True, witnesses=("memo_get.result", "memo_get.ensures.model"),
          evidence="""(elim known.after-match-memo_get.branch [
      | inl way ↦ inl (way.in-Unknown.is, grind only (way.value-is, way.grow.ensures.model))
      | inr way ↦ inr (grind only way.after-match-memo_get-2.branch, way.end-state,
          grind only (way.value-is, way.memo_found.ensures.value))
    ])""")
    for fn, model in (("first_round", "Round"), ("memo_dispatch", "Dispatch")):
        signature = memo_signature(fn)
        block = (target / "src/parser.rt").read_text().split(signature, 1)[1].split("\n}", 1)[0]
        arms = re.findall(r"(Memoized::\w+(?:\s*\|\s*Memoized::\w+)*) =>", block)
        if len(arms) != (3 if fn == "first_round" else 14):
            raise ValueError(f"unexpected {fn} dispatch")
        proofs = []
        for rule, raw in (("DottedName", "dotted_name_raw"), ("Attr", "attr_raw")):
            child = "memo_dispatch" if fn == "first_round" else raw
            proofs.append(dispatch_proof(arms, rule, child))
        paths(target, "parser", fn, signature, "Growth", model, f"{model.lower()}_model", (), MEMO_ARGS,
              recursive=True, proof_module="Dotted", evidence=f"({', '.join(proofs)})")
    tail = {
        "-then-not-at": "(grind default_tactic)",
        "": "((λ _. (grind default_tactic, known.dotted_name_node.ensures.model)), grind default_tactic)",
    }
    for fn, model, proof, evidence in (
        ("dotted_name_extend", "Extend", "extend_model", child_call("parse_dotted_name", tail)),
        ("dotted_name_raw", "Raw", "raw_model", choice_evidence("dotted_name_extend", "known.dotted_name_first.ensures.model")),
        ("parse_dotted_name", "Parse", "dotted_parse_model", depth_evidence("left_recursive")),
    ):
        signature = pattern_signature(fn)
        if fn == "dotted_name_extend":
            signature = signature.removeprefix("pub(super) ")
        paths(target, "parser/import", fn, signature, "Dotted", model, proof, tuple(k for k in evidence if k),
              MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def attribute_tail():
    return {
        "-then-not-at": "(grind default_tactic)",
        "": """((λ _. (known.element-value.value, grind only (known.element-value.is, known.deref.ensures.value),
            known.finish.ensures.model)), grind default_tactic)""",
    }


def slice_tail(closed):
    slices = hit_outcomes(closed, repeat=True)
    slices["-else-found-2"] = slices.pop("-else-found")
    index = {k: f"""inl (grind default_tactic, (known.borrow-parse_slices.new,
        known.parse_slices-found.result, known.parse_slices-found.ensures.tuple, {v}))""" for k, v in slices.items()}
    index["-then-not-at"] = "inr (grind default_tactic)"
    return index


def call_lists(source="target"):
    result = {}
    number = "-2" if source == "fallback" else ""
    for branch in ("-in_err-args", "-in_err-keywords", ""):
        tail = f"known.finish{number}.ensures.model"
        for field in ("keywords", "args"):
            if branch == "-in_err-args" and field == "keywords":
                continue
            failed = branch == f"-in_err-{field}"
            status, tag = ("in_err", "Err") if failed else ("in_ok", "Ok")
            value = f"known.{status}-{field}{number}"
            suffix = ("-3" if number else "-2") if field == "keywords" else number
            inputs = f"known.deref{suffix}.ensures.value, "
            if source == "cached":
                suffix = "-in-Some" if field == "keywords" else ""
                inputs = "known.new.ensures.value, known.deref.ensures.value, " if field == "keywords" else ""
            elif source == "generator" and field == "keywords":
                inputs = "known.new.ensures.value, " + inputs
            rest = "(refl, known.end-state)" if failed else tail
            tail = f"""(known.borrow-add_list{suffix}.new, {tag} {value}.field-0,
            grind only ({inputs}{value}.is, known.add_list-{field}{number}.ensures.model),
            {rest})"""
        if source == "generator":
            tail = f"(known.singleton_seq.result, known.singleton_seq.ensures.model, {tail})"
        result[branch + number if branch else ""] = tail
    return result


def generator_tail(target_lookup):
    lists = call_lists("generator")
    if target_lookup:
        finish = {}
        for path, tail in lists.items():
            branches = followed(True, "known.borrow-followed_by_lookahead.new", tail)
            finish[path] = branches.pop("")
            finish.update(branches)
    else:
        finish = lists
    outcomes = hit_outcomes(finish, repeat=True)
    outcomes["-else-found-2"] = outcomes.pop("-else-found")
    return {key: f"""(λ _. (known.borrow-parse_genexp.new, known.parse_genexp-found.result,
        known.parse_genexp-found.ensures.comprehension, {outcome}))""" for key, outcome in outcomes.items()}


def argument_tail(closed, *, match="match-found-2"):
    success = {"-then-not-at-2": "inr (grind default_tactic)"}
    success.update({path: f"inl (grind default_tactic, {tail})" for path, tail in closed.items()})
    outcomes = {"-in_err-found-2": "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl, known.end-state)"}
    for path, result in success.items():
        outcomes[path] = f"""inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
            ((known.{match}.value-field-0, known.{match}.value-field-1, known.{match}.value-field-2),
            elim known.{match}.branch [
              | inl way ↦ grind default_tactic
              | inr way ↦ grind default_tactic
            ], {result}))"""
    return {path: f"""(known.borrow-parse_arguments.new, known.parse_arguments-found.result,
        known.parse_arguments-found.ensures.model, {outcome})""" for path, outcome in outcomes.items()}


def target_call_tail():
    closed = {}
    for path, tail in call_lists().items():
        branches = followed(True, "known.borrow-followed_by_lookahead.new", tail)
        closed[path] = branches.pop("")
        closed.update(branches)
    invoke = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for path, term in argument_tail(closed).items():
        invoke[path] = f"(λ _. inl (grind default_tactic, {term}))"
    return invoke


def call_tails():
    invoke = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for path, tail in call_lists("cached").items():
        invoke[path or "-in-Some"] = f"""(λ _. inl (grind default_tactic, (known.start.result, known.start.is,
            known.cached_argument.result, known.cached_argument.ensures.model, Some known.in-Some-cached_argument.field-0,
            known.in-Some-cached_argument.is,
            ((known.cached_argument.ensures.value known.in-Some-cached_argument.field-0
              known.in-Some-cached_argument.is).1, {tail}))))"""
    for path, tail in argument_tail(call_lists("fallback")).items():
        invoke[path] = f"""(λ _. inl (grind default_tactic, (known.start.result, known.start.is,
            known.cached_argument.result, known.cached_argument.ensures.model, None, known.in-None-cached_argument.is,
             {tail})))"""
    return generator_tail(False), invoke


def target_calls(target):
    generator, invoke = generator_tail(True), target_call_tail()
    for name, result, proof, tail in (
        ("t_primary_generator", "GenerateTarget", "target_generator", generator),
        ("t_primary_call", "Invoke", "target_call", invoke),
    ):
        header = (pattern_signature(name).removeprefix("pub(super) ") if name == "t_primary_generator"
                  else native_atoms.signature(name))
        body = child_call("parse_t_primary", tail, "known.parse_t_primary-found.ensures.whole ready")
        module = "GeneratorCall" if name == "t_primary_generator" else "CallRest"
        paths(target, "parser/target", name, header, module, result, proof, tuple(k for k in body if k),
              MEMO_ARGS[:-1], recursive=True, label="target_call",
              evidence={k: f"(λ n ready. {term})" for k, term in body.items()})
    labels = {"t_primary_attribute": "target_attr", "t_primary_subscript": "target_sub n",
              "t_primary_generator": "target_call n", "t_primary_call": "target_call n"}
    facts = native_choices.ordered((*labels, "t_primary_atom"), lambda child, tail: choice_evidence(
        child, tail, f"known.{child}-found.ensures.{labels[child]}"), "known.t_primary_atom.ensures.target_base")
    paths(target, "parser/target", "t_primary_raw", pattern_signature("t_primary_raw"), "TargetCalls", "Raw",
          "target_raw", tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, label="target_member",
          evidence={key: f"(λ n. {term})" for key, term in facts.items()})
    primary_dispatch(target, "TPrimary", "t_primary_raw", "target_member", "TargetCalls", "target_dispatch")


def primary_tails(target):
    generator, invoke = call_tails()
    closed = {"-then-not-at-2": "inr (grind default_tactic)",
              "": "inl (grind default_tactic, known.finish.ensures.model)"}
    index = slice_tail(closed)
    for name, result, proof, tail in (
        ("call_with_generator", "Generate", "generator_rule_model", generator),
        ("call", "CallRule", "invoke_model", invoke),
        ("subscript", "Index", "index_rule_model", index),
    ):
        header = (pattern_signature(name).removeprefix("pub(super) ") if name == "call_with_generator"
                  else native_atoms.signature(name))
        calls = child_call("parse_primary", tail, "known.parse_primary-found.ensures.whole ready")
        bind = "ready" if name == "subscript" else "n ready"
        facts = {key: f"(λ {bind}. {term})" for key, term in calls.items()}
        module = {"subscript": "Subscript", "call_with_generator": "GeneratorCall", "call": "Invoke"}[name]
        paths(target, "parser/expression", name, header, module, result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="member")


def primary_raw(target):
    calls = child_call("parse_primary", attribute_tail(), "known.parse_primary-found.ensures.whole ready")
    member = {key: f"(λ ready. {proof})" for key, proof in calls.items()}
    paths(target, "parser/expression", "attribute", native_atoms.signature("attribute"), "PrimaryRaw", "Member",
          "attribute_model", tuple(k for k in member if k), MEMO_ARGS[:-1], recursive=True, evidence=member, label="member")
    actions = ("attribute", "call_with_generator", "call", "subscript", "parse_atom")
    facts = native_choices.ordered(actions, lambda child, tail: choice_evidence(
        child, tail, f"known.{child}-found.ensures.member" + ("" if child == "attribute" else " n")),
        "known.parse_atom.ensures.display")
    paths(target, "parser/expression", "primary_raw", pattern_signature("primary_raw"), "Subscript", "Primary",
          "primary_raw_model", tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, label="member",
          evidence={key: f"(λ n. {term})" for key, term in facts.items()})
    primary_dispatch(target, "Primary", "primary_raw", "member", "Subscript", "primary_dispatch")


def primary_dispatch(target, rule, name, label, module, proof):
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count(f"Memoized::{rule}") != 1:
        raise ValueError("unexpected primary dispatch")
    child = dispatch_proof(arms, rule, name, f"{label} n")
    paths(target, "parser", "memo_dispatch", header, module, "Dispatch", proof, (), MEMO_ARGS,
          recursive=True, label=label, evidence=f"(λ n. {child})")


def attributes(target):
    build = """((λ _. (known.add_name-name.result, grind default_tactic,
        known.add_name-name.ensures.model, grind default_tactic)), grind default_tactic)"""
    retries = {"-then-not-at": "(grind default_tactic)", "-in_err-name": build, "": build}
    calls = choice_evidence("parse_attr", "")
    for key, value in retries.items():
        calls[key] = choice_evidence("parse_attr", value)[""]
    match = child_call("parse_attr", {
        "-then-followed_by_pattern_stop": "(grind default_tactic)",
        "": "(grind default_tactic, λ _. known.finish.ensures.model)",
    })
    raw = child_call("parse_name_or_attr", attribute_tail())
    for fn, model, proof, evidence in (
        ("parse_attr", "Parse", "attr_model", depth_evidence("left_recursive")),
        ("attr_raw", "Raw", "attr_raw_model", raw),
        ("parse_name_or_attr", "Base", "base_model", native_choices.descending(calls)),
        ("parse_value_pattern", "Value", "value_model", native_choices.descending(match)),
    ):
        paths(target, "parser/pattern", fn, pattern_signature(fn), "Attribute", model, proof,
              tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def start_parser(target):
    branches = ("-then-len-gt1431655765", "-then-not-ends_with_end_of_file")
    paths(target, "parser", "start_parser", "fn start_parser(tokens: &[Token]) -> Result<Parser, ParseError>",
          "Setup", "Start", "start_model", branches)
    paths(target, "parser", "start_owned",
          "fn start_owned(tokens: Vec<Token>, buffers: &mut ParseBuffers) -> Result<Parser, ParseError>",
          "Setup", "Start", "start_model", branches, ("tokens",))


def rule_values(target):
    for name, value in (
        ("node", "NodeId"),
        ("lookahead", "()"),
        ("operator", "Operator"),
        ("nodes", "Vec<NodeId>"),
        ("comparison", "(CmpOperator, NodeId)"),
        ("arguments", "(Vec<NodeId>, Vec<NodeId>)"),
        ("pair", "(Option<NodeId>, NodeId)"),
        ("pairs", "(Vec<Option<NodeId>>, Vec<NodeId>)"),
        ("parameter", "NameDefaultPair"),
        ("slash_defaults", "SlashWithDefault"),
        ("star_parameters", "StarEtc"),
    ):
        model = name.title().replace("_", "")
        signature = f"fn from_{name}(step: Step<{value}>) -> Step<RuleValue>"
        paths(target, "parser", f"from_{name}", signature, "RuleValues", model, f"from_{name}_model",
              ("-in_err-step",), ("step",))


def depth(target):
    paths(target, "parser", "start_offset", "fn start_offset(state: &Parser, pos: usize) -> usize",
          "Depth", "Offset", "offset_model", (), ("state.now", "pos"))
    paths(target, "parser", "descend", "fn descend(state: &Parser, pos: usize, budget: usize) -> Result<usize, ParseError>",
          "Depth", "Descend", "descend_model", (), ("state.now", "pos", "budget"))


def lookahead(target):
    for name, result in (("at", "bool"), ("optional", "usize"), ("forced", "Result<usize, ParseError>")):
        signature = f"fn {name}(state: &Parser, pos: usize, kind: TokenKind) -> {result}"
        paths(target, "parser", name, signature, "Lookahead", name.capitalize(), f"{name}_model",
              (), ("state.now", "pos", "kind"))


def soft_words(target):
    paths(target, "parser", "same_text",
          "pub(crate) fn same_text(source: &[u8], range: TextRange, word: &[u8]) -> bool",
          "SoftWords", "Same", "same_model", ("-then-source-word", "-then-sub-len"),
          ("source.now", "range", "word.now"))
    paths(target, "parser", "at_soft_keyword",
          "fn at_soft_keyword(source: &[u8], state: &Parser, pos: usize, word: &[u8]) -> bool",
          "SoftWords", "Soft", "soft_model", (), ("source.now", "state.now", "pos", "word.now"))


def spans(target):
    paths(target, "parser", "last_solid_end", "fn last_solid_end(state: &Parser, end: usize, start: usize) -> usize",
          "Spans", "Last", "last_model", (), ("state.now", "end", "start"), reuse=True)
    paths(target, "parser", "end_offset", "fn end_offset(state: &Parser, start: usize, end: usize) -> usize",
          "Spans", "End", "end_model", (), ("state.now", "start", "end"))
    signature = "pub(super) fn node_range(state: &Parser, start: usize, end: usize) -> TextRange"
    paths(target, "parser/action", "node_range", signature, "Spans", "Range", "range_model", (),
          ("state.now", "start", "end"))


def arena(target):
    signature = "pub fn push(&mut self, node: Node) -> Result<NodeId, ParseError>"
    paths(target, "tree", "push", signature, "Arena", "Push", "push_model", ("-else-try_from",),
          ("self.old", "self.new", "node"), owner="Tree")


def actions(target):
    paths(target, "parser/action", "track_pattern", "fn track_pattern(old: bool, kind: &NodeKind) -> bool",
          "PatternMark", "Marked", "tracked_model", (), ("old", "kind.now"))
    ranged = """pub(super) fn add_with_range(
    state: &mut Parser,
    kind: NodeKind,
    range: TextRange,
) -> Result<NodeId, ParseError>"""
    paths(target, "parser/action", "add_with_range", ranged, "Actions", "Installed", "installed_model", (),
          ("state.old", "state.new", "kind", "range"), witnesses=("borrow-push.new", "push.ensures.model"),
          evidence="(grind default_tactic) (λ id eq. grind only (known.push.ensures.value, eq))")
    literal = """pub(super) fn add_literal(
    state: &mut Parser,
    literal: Literal,
    unicode: Option<Literal>,
) -> Result<NodeId, ParseError>"""
    paths(target, "parser/action", "add_literal", literal, "Actions", "Inserted", "inserted_model", (),
          ("state.old", "state.new", "literal", "unicode"), evidence="known.add_with_range.ensures.model")
    args = ("state.old", "state.new", "kind", "start", "end")
    add = """pub(super) fn add_node(
    state: &mut Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Result<NodeId, ParseError>"""
    paths(target, "parser/action", "add_node", add, "Actions", "Add", "add_model", (), args,
          witnesses=("node_range-range.result", "borrow-push.new", "node_range-range.ensures.model",
                     "push.ensures.model"))
    finish = "pub(super) fn finish(state: &mut Parser, kind: NodeKind, start: usize, end: usize) -> Step<NodeId>"
    paths(target, "parser/action", "finish", finish, "Actions", "Finish", "finish_model", ("-in_err-node",), args,
          witnesses=("add_node-node.result", "add_node-node.ensures.model"))
    solid = """pub(super) fn finish_solid(
    state: &mut Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Step<NodeId>"""
    paths(target, "parser/action", "finish_solid", solid, "Actions", "FinishSolid", "finish_solid_model",
          ("-in_err-node",), args,
          witnesses=("start_offset.result", "last_solid_end.result", "borrow-push.new", "push-node.result",
                     "start_offset.ensures.model", "last_solid_end.ensures.model", "push-node.ensures.model"),
          evidence="""(grind only (known.track_pattern-patterns.ensures.model.0, known.end-state))
    (grind default_tactic)""")


def singletons(target):
    for module, name, arg, value, model, proof in (
        ("action", "singleton_seq", "node", "NodeId", "Nodes", "single_node"),
        ("action", "singleton_range", "range", "TextRange", "Ranges", "single_range"),
        ("display", "singleton_optional", "key", "Option<NodeId>", "Keys", "single_key"),
    ):
        signature = f"pub(super) fn {name}({arg}: {value}) -> Vec<{value}>"
        paths(target, f"parser/{module}", name, signature, "Singletons", model, proof, (), (arg,))
    paths(target, "parser", "first_item", "fn first_item(value: NodeId, end: usize) -> Sequence",
          "Singletons", "First", "first_model", (), ("value", "end"),
          witnesses=("singleton_seq.result", "singleton_seq.ensures.model"))


def separated_item(target):
    signature = """fn separated_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Separated,
) -> Step<NodeId>"""
    block = (target / "src/parser.rt").read_text().split(signature, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"Separated::(\w+) =>", block)
    children = {
        "CommaImportFromAsName": "way.parse_import_from_as_name.ensures.model",
        "CommaDottedAsName": "way.parse_dotted_as_name.ensures.model",
        "OrConjunction": "way.parse_conjunction.ensures.logic",
        "AndInversion": "(λ ready. way.parse_inversion.ensures.prefix ready.0 ready.1)",
        "VbarClosedPattern": "way.parse_closed_pattern.ensures.lookup",
    }
    indexed = {"CommaExpression": "way.parse_expression.ensures.expr",
               "CommaArgument": "way.argument_item.ensures.argument",
               "CommaSliceOrStarred": "way.slice_or_starred.ensures.slice",
               "CommaStarExpression": "way.parse_star_expression.ensures.star",
               "CommaTypeParam": "way.parse_type_param.ensures.parameter"}
    lines = {"SemiSimpleStmt": "way.parse_simple_stmt.ensures.action",
             "CommaWithItem": "way.parse_with_item.ensures.action",
             "VbarClosedPattern": "(way.parse_closed_pattern.ensures.lookup, way.parse_closed_pattern.ensures.patterns)"}
    if len(arms) != 12 or not (children.keys() | indexed.keys() | lines.keys()) <= set(arms):
        raise ValueError("unexpected separated item dispatch")
    for module, proof, label, calls in (("Separated", "item_model", "model", children),
                                        ("IndexedItems", "indexed_item", "items", indexed),
                                        ("StatementItems", "statement_item", "lines", lines)):
        cases = []
        for arm in arms:
            call = calls.get(arm, "tt")
            cases.append(f"(_, _, way.in-{arm}.is, way.value-is, {call})")
        branches = native_rules.branches(cases, "which")
        paths(target, "parser", "separated_item", signature, module, "Item", proof,
              ("-then-not-at",), ("source.now", "state.old", "state.new", "pos", "budget", "which"),
              witnesses=("separator.result", "separator.ensures.value"), recursive=True, label=label, evidence={
                  "-then-not-at": "(inr (grind default_tactic))",
                  "": f"(inl (grind default_tactic, (grind default_tactic, known.next.result, known.next.is, {branches})))",
              })


def repeat_separated(target):
    repeat_nodes(target, "parser", "repeat_separated", "separated_item", "Repeat", "repeat", separated=True)


def repeat_lambda_params(target):
    repeat_nodes(target, "parser/lambda", "repeat_param_no_default", "parse_lambda_param_no_default",
                 "PlainParams", "params")


COMMA_LOOPS = (
    ("target", "del_target", "parse_del_target", "lookup", "deleting"),
    ("target", "star_target", "parse_star_target", "targets f", "target"),
    ("expression", "star_named_expression", "parse_star_named_expression", "named", "named"),
    ("pattern", "maybe_star_pattern", "parse_maybe_star_pattern", "model level", "maybe"),
    ("pattern", "positional_pattern", "parse_pattern", "model level", "positional"),
)


PREFIX_LOOPS = (*COMMA_LOOPS, ("comprehension", "if_condition", "parse_disjunction", "logic", "conditions"))


def target_item(rule, *, repeat=False, descend=False):
    call = f"known.parse_{rule}-found"
    old = "known.loop-state.state" if repeat else "known.args.state.old"
    pos = "(known.loop-state.sequence-end + 1)" if repeat else "known.args.pos"
    budget = "known.in_ok-budget.field-0" if descend else "known.args.budget"
    cached = "" if rule == "star_target" else f"{call}.ensures.lookup "
    return (f"targets.{rule}_item known.args.source.now {old} known.borrow-parse_{rule}.new {pos} "
            f"{budget} {call}.result {cached}{call}.ensures.targets f")


def comma_loops(target):
    args = ("source.now", "state.old", "budget", "sequence")
    initial = " ".join(f"now.args.{arg}" for arg in args)
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    invariants = target / "proofs/Invariants.antt"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = ("use Rattle.seedbed_python.specs.CommaLoop as commas\n"
           "use Rattle.seedbed_python.specs.CommaLists as namedlists\n"
           "use Rattle.seedbed_python.specs.TargetLoop as targets\n")
    inv = use + invariants.read_text()
    layers = "use Rattle.seedbed_python.specs.PatternEntry as patternentry\n"
    if layers not in inv:
        inv = layers + inv
    if layers not in lib.read_text():
        use += layers
    text = link.replace_once(lib.read_text(), needs, "from Prim.Native.Nat use ◌+◌\n" + use + needs)
    for module, rule, child, label, spec in PREFIX_LOOPS:
        name = f"repeat_{rule}"
        prefix = f"parser-{module}-{name}"
        signature = f"""fn {name}(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError>"""
        indexed = module == "target"
        model = "TargetLoop" if indexed else "CommaLoop"
        alias = "targets" if indexed else "commas"
        instance = f"(targets.{spec} f)" if indexed else f"commas.{spec}"
        bind = "λ f. " if indexed else ""
        track = "(known.loop-state.invariant.1 f)" if indexed else "known.loop-state.invariant.1"
        item = target_item(rule, repeat=True) if indexed else f"known.{child}-found.ensures.{label}"
        contract = f"Repeat {model.lower()}.{spec}"
        invariant = f"{alias}.Track {alias}.{spec} {initial} now.state.old now.sequence"
        if module == "expression":
            model, contract = "CommaLists", "Names"
            instance = "namedlists.named"
            invariant = f"commas.Track {instance} {initial} now.state.old now.sequence"
        if module == "pattern":
            bind = "λ level. "
            instance = f"(commas.{spec}_at (patternentry.layer level))"
            track = "(known.loop-state.invariant.1 level)"
            invariant = f"((level : ℕ) → commas.Track {instance} {initial} now.state.old now.sequence)"
            contract = f"PatternRepeat commaloop.{spec}_at"
        ensure_model(target, f"parser/{module}", signature, model, contract, (*args, "state.new"),
                     recursive=True, label="comma", domain=native_edges.PATTERN_LEVEL if module == "pattern" else None)
        old = f"""{prefix} = record {{
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
        stronger = old[:-1] + f" ×\n      {invariant};"
        inv = link.replace_once(inv, old, stronger)
        current = """known.loop-state.state
    (record { items = known.loop-state.sequence-items; end = known.loop-state.sequence-end })"""
        call = f"""{current} known.borrow-{child}.new known.{child}-found.result {track}
    (inl (grind default_tactic, {item}))"""
        end = f"{bind}commas.end_comma {instance} {inputs} known.args.state.new _"
        stop = f"{end}\n    {call} known.end-state"
        proofs = {
            "loop-state-init": f"(grind default_tactic, {bind}commas.begin_comma {instance} {inputs})",
            "loop-state-preserved": f"""(grind default_tactic, {bind}commas.keep_comma {instance} {inputs}
    {call} known.in-Some.field-0 known.borrow-push.new (grind default_tactic) known.if-end-end.is
    (grind default_tactic) (grind only (known.ranges-loop-state.sequence-items-facts.0, known.wide_words.address_space)))""",
            "returns-then-not-at-clause-comma": f"""{end}
    {current} known.loop-state.state (Ok None) {track} (inr (grind default_tactic))
    known.end-state (Ok None, refl, refl)""",
            "returns-in_err-found-clause-comma": f"{stop} (Err known.in_err-found.field-0, known.in_err-found.is, refl)",
            "returns-clause-comma": f"""{stop}
    (elim known.after-match-found-2.branch [
      | inl way ↦ (Ok (Some way.in-Some.field-0), grind default_tactic, (way.if-end-end.is, refl))
      | inr way ↦ (Ok None, grind default_tactic, refl)
    ])""",
        }
        for suffix, proof in proofs.items():
            goal = f"{prefix}-{suffix}"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    invariants.write_text(inv)
    lib.write_text(text)


def repeat_nodes(target, file_name, name, child, specs, suffix, *, separated=False, variant="",
                 sequence="Sequence", explicit_frame=False):
    prefix = f"{file_name.replace('/', '-')}-{name}"
    args = ("source.now", "state.old", "budget", *(("which",) if separated else ()), "sequence")
    initial = " ".join(f"now.args.{arg}" for arg in args)
    file = target / "proofs/Invariants.antt"
    old = f"""{prefix} = record {{
  loop-found = λ now. Preserves now.args.state.old now.state.old;"""
    tracks = [(specs, suffix, "model", ".1")]
    if separated:
        tracks.append(("IndexedItems", "items", "items", ".2"))
        tracks.append(("StatementItems", "lines", "lines", ".3"))
    if specs == "StringRuns":
        tracks.append(("StringChoice", "nested_" + suffix, "emission", ".2"))
    imports = ""
    new = old[:-1]
    for module, _, _, _ in tracks:
        imports += f"from Rattle.seedbed_python.specs.{module} use Track{variant} as Track{module}{variant}\n"
        new += f" ×\n      Track{module}{variant} {initial}\n          now.state.old now.sequence"
    file.write_text(imports + link.replace_once(file.read_text(), old, new + ";"))
    which = "\n    which: Separated," if separated else ""
    signature = f"""fn {name}(
    source: &[u8],
    state: &mut Parser,
    budget: usize,{which}
    sequence: {sequence},
) -> Result<{sequence}, ParseError>"""
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    imports = ""
    init, keep = [], []
    for module, rule, label, slot in tracks:
        child_label = "opening" if module == "StringRuns" else "model" if module == "StringChoice" else label
        comparison = f"known.{child}-found.ensures.{child_label}"
        if module == "StringChoice" and variant == "Templates":
            comparison = f"(λ ready. {comparison} ready.0 ready.1)"
        call = f"""known.loop-found.state
    (record {{ items = known.loop-found.sequence-items; end = known.loop-found.sequence-end }})
    known.borrow-{child}.new known.{child}-found.result
    known.loop-found.invariant{slot} {comparison}"""
        if variant == "Parts" and module == "StringRuns":
            call += f" known.{child}-found.ensures.frame.3.1"
        stop = f"{call} (grind default_tactic)"
        paths(target, file_name, name, signature, module, "Repeat" + variant, f"end_{rule}",
              ("-in_err-found",), (*args, "state.new"), recursive=True, label=label, evidence={
                  "-in_err-found": f"{stop} (Err known.in_err-found.field-0, known.in_err-found.is, refl)",
                  "": f"""{stop}
    (elim known.after-match-found-2.branch [
      | inl way ↦ (Ok (Some way.in-Some.field-0), grind default_tactic, (way.if-end-end.is, refl))
      | inr way ↦ (Ok None, grind default_tactic, refl)
    ])""",
              })
        imports += f"from Rattle.seedbed_python.specs.{module} use begin_{rule}, keep_{rule}\n"
        init.append(f"begin_{rule} {inputs}")
        if variant == "Parts" and module == "StringRuns":
            call += f" known.{child}-found.ensures.frame.0"
        keep.append(f"""keep_{rule} {inputs} {call}
    known.in-Some.field-0 known.borrow-push.new (grind default_tactic) known.if-end-end.is (grind default_tactic)
    (grind only (known.ranges-loop-found.sequence-items-facts.0, known.wide_words.address_space))""")
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    for ending, proof in (("init", ", ".join(init)), ("preserved", ", ".join(keep))):
        goal = f"{prefix}-loop-found-{ending}"
        frame = "grind default_tactic"
        if explicit_frame and ending == "preserved":
            frame = f"grind only (known.loop-found.invariant.0, known.{child}-found.ensures.frame)"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = ({frame}, {proof})
"""
    if explicit_frame:
        for path in ("-in_err-found", ""):
            goal = f"{prefix}-returns{path}-clause-frame"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = grind only (known.loop-found.invariant.0, known.{child}-found.ensures.frame, known.end-state)
"""
    lib.write_text(text)


def repeat_line(target):
    signature = """fn repeat_statement(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError>"""
    ensure_model(target, "parser/statement", signature, "BatchStream", "Comparison",
                 ("source.now", "state.old", "budget", "sequence", "state.new"), recursive=True,
                 label="action", domain="compound")
    streams = "Rattle.seedbed_python.specs.BatchStream"
    file = target / "proofs/Invariants.antt"
    anchor = """parser-statement-repeat_statement = record {
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
    stronger = anchor[:-1] + """ ×
      ((level : ℕ) → TrackStream (layers.compound level) now.args.source.now now.args.state.old
          now.args.budget now.args.sequence now.state.old now.sequence);"""
    file.write_text("use Rattle.seedbed_python.specs.Nesting as layers\n" +
                    f"from {streams} use Invariant as TrackStream\n" +
                    link.replace_once(file.read_text(), anchor, stronger))
    inputs = """(layers.compound level) known.args.source.now known.args.state.old known.args.budget
    known.args.sequence"""
    current = """known.loop-state.state
    (record { items = known.loop-state.sequence-items; end = known.loop-state.sequence-end })"""
    stream = f"""{current}
    known.borrow-statement_batch.new known.statement_batch-found.result (known.loop-state.invariant.1 level)
    (grind only (known.ends_statements.ensures.value, known.if-ends_statements.is))
    (known.statement_batch-found.ensures.action level)"""
    appended = """known.in-Some.field-0 known.match-value.sequence-items (grind default_tactic) known.if-end-end.is
    (elim known.match-value.branch [
      | inl way ↦ (batch_types.parser-statement-Statements.One way.in-One.field-0, way.in-One.is,
          (grind only (way.push.ensures.value, way.sequence-items-is),
           grind only (known.ranges-loop-state.sequence-items-facts.0, known.wide_words.address_space)))
      | inr way ↦ (batch_types.parser-statement-Statements.Many way.in-Many.field-0, way.in-Many.is,
          grind only (way.seq_extend-items.ensures.model, way.deref.ensures.value, way.sequence-items-is))
    ])"""
    failed = f"λ level. early_under {inputs} known.args.state.new _\n    {stream}"
    proofs = {
        "loop-state-init": f"(grind default_tactic, λ level. begin_under {inputs})",
        "loop-state-preserved": f"(grind default_tactic, λ level. keep_under {inputs}\n    {stream}\n    {appended})",
        "returns-then-ends_statements-clause-action": f"""λ level. end_under {inputs} known.args.state.new _
    {current} (known.loop-state.invariant.1 level) (grind default_tactic) (grind default_tactic)""",
        "returns-in_err-found-clause-action": f"""{failed}
    (inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
        "returns-clause-action": f"""{failed}
    (inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, inl (way.if-end-end.is, (refl, known.end-state)))
      | inr way ↦ inl (grind default_tactic, (refl, known.end-state))
    ]))""",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = f"from {streams} use begin_under, keep_under, early_under, end_under\n"
    imports += "use Rattle.seedbed_python.types as batch_types\n"
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    for ending, proof in proofs.items():
        goal = f"parser-statement-repeat_statement-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
    batch = """known.new.result, known.new.ensures.value, known.repeat_statement-sequence.result,
        known.repeat_statement-sequence.ensures.action level, {}"""
    result = "inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is, grind default_tactic)"
    exits = {"-in_err-sequence": "inl (known.in_err-sequence.field-0, known.in_err-sequence.is, refl)",
             "-then-end-pos": result, "": result}
    action = native_choices.descending({k: batch.format(term) for k, term in exits.items()})
    paths(target, "parser/statement", "parse_statements",
          pattern_signature("parse_statements").replace("NodeId", "Vec<NodeId>"), "BatchStream", "Stream",
          "stream_under", tuple(key for key in action if key), MEMO_ARGS[:-1], recursive=True, label="action",
          evidence=action, domain="compound")


PUBLIC_CONTRACTS = {
    ("lexer", "tokenize"): {
        "startup_model": "Whole.Public source.now result",
    },
    ("lexer", "tokenize_batched"): {
        "startup_model": "Whole.Public source.now result",
    },
    ("parser", "parse_rule"): {
        "model": "PublicRule.Public source.now tokens.now rule result",
    },
    ("parser", "parse"): {
        "whole": "WholeFile.Parse source.now tokens.now result",
        "correct": "WholeCorrect.Parsed source.now tokens.now result",
    },
    ("check", "check"): {
        "exact": "WholeCheck.Alone source.now tokens.now arena.now result",
    },
    ("check", "parse_checked"): {
        "exact": "WholeCheck.Outcome source.now tokens.now result",
        "correct": "WholeCorrect.Correct source.now tokens.now result",
    },
    ("check", "parse_checked_owned"): {
        "exact": "WholeCheck.Outcome source.now tokens result",
        "correct": "WholeCorrect.Correct source.now tokens result",
    },
    ("check", "parse_checked_reusing"): {
        "exact": "WholeCheck.Outcome source.now tokens result",
        "correct": "WholeCorrect.Correct source.now tokens result",
    },
}


def check_public_contracts(target):
    for (file, name), required in PUBLIC_CONTRACTS.items():
        source = (target / f"src/{file}.rt").read_text().partition(port_runtime.TESTS)[0]
        header = f"#[total]\npub fn {name}("
        if source.count(header) != 1:
            raise ValueError(f"expected one total public definition of {name}")
        _, body = source.split(header)
        contract, brace, _ = body.partition("\n{\n")
        if not brace or re.search(r"\b(fn|requires|total_if|panics_only_if)\b", contract):
            raise ValueError(f"expected unconditional contract on {name}")
        for label, statement in required.items():
            module, predicate = statement.split(".", 1)
            alias = module.lower()
            use = f"ghost {{ use Rattle.seedbed_python.specs.{module} as {alias} }};"
            clause = f"    ensures {label} {{ {alias}.{predicate} }}"
            if source.splitlines().count(use) != 1 or contract.splitlines().count(clause) != 1:
                raise ValueError(f"expected {name}.{label} to require {statement}")


def check_program(source, target):
    def tokens(text):
        return [token for token, *_ in port_runtime.tokens(text)]

    for path in source.rglob("*.rs"):
        name = path.relative_to(source).with_suffix("").as_posix()
        linked = port_runtime.erase(name, (target / f"{name}.rt").read_text())
        original = path.read_text()
        if original != linked and tokens(original) != tokens(linked):
            raise ValueError(f"the contracts changed the executable source of {name}")


def byte_tests(target):
    module = "ByteTests"
    for file, rows in (
        ("ascii", [("byte_at", "ByteAt", "byte_model", "pos"),
                   ("is_line_end", "LineEnd", "line_model", "byte"),
                   ("is_digit", "Digit", "digit_model", "byte"),
                   ("is_name_start", "NameStart", "name_start_model", "byte"),
                   ("is_name_continue", "NameContinue", "continue_model", "byte")]),
        ("cursor", [("starts_gap", "StartsGap", "gap_model", "byte")]),
        ("name", [("starts_name", "StartsName", "initial_model", "byte")]),
        ("string", [("is_quote", "Quote", "quote_model", "byte")]),
        ("number", [("is_hex_digit", "Hex", "hex_model", "byte"),
                    ("is_float_tail", "FloatTail", "float_model", "byte")]),
    ):
        link.connect(target, module, file, rows, alias=module.lower())
    paths(target, "lexer/number", "in_radix", "fn in_radix(radix: Radix, byte: u8) -> bool",
          module, "Radix", "radix_model", (), ("radix", "byte"))


def number_groups(target):
    args = ("source.now", "start", "radix")
    paths(target, "lexer/number", "scan_radix", "fn scan_radix(source: &[u8], start: usize, radix: Radix) -> usize",
          "RadixDigits", "Scan", "scan_radix_model", (), args)
    paths(target, "lexer/number", "scan_groups",
          "fn scan_groups(source: &[u8], start: usize, radix: Radix) -> Result<usize, LexError>",
          "NumberGroups", "Scan", "scan_groups_model", ("-then-not-in_radix",), args)


def number_words(target):
    word = "(source: &[u8], pos: usize, word: &[u8]) -> bool"
    args = ("source.now", "pos", "word.now")
    paths(target, "lexer/number", "starts_with", "fn starts_with" + word, "NumberWords", "Starts", "starts_with_model",
          ("-then-sub-len", "-then-source-word"), args)
    paths(target, "lexer/number", "word_at", "fn word_at" + word, "NumberWords", "At", "word_at_model",
          ("-then-not-starts_with",), args)
    paths(target, "lexer/number", "keyword_follows", "fn keyword_follows(source: &[u8], pos: usize) -> bool",
          "NumberWords", "Follows", "follows_model", (), ("source.now", "pos"))
    paths(target, "lexer/number", "end_of_number", "fn end_of_number(source: &[u8], end: usize) -> Result<usize, LexError>",
          "NumberWords", "End", "end_of_number_model", (), ("source.now", "end"))


def number_tail(target):
    paths(target, "lexer/number", "skip_byte", "fn skip_byte(source: &[u8], pos: usize, lower: u8, upper: u8) -> usize",
          "NumberTail", "Skip", "skip_model", (), ("source.now", "pos", "lower", "upper"))
    paths(target, "lexer/number", "only_zeros", "pub(crate) fn only_zeros(source: &[u8], start: usize, end: usize) -> bool",
          "NumberTail", "Only", "zeros_model", ("-then-source-ne95",), ("source.now", "start", "end"))
    paths(target, "lexer/number", "lex_imaginary", "fn lex_imaginary(source: &[u8], start: usize) -> Result<usize, LexError>",
          "NumberTail", "Imaginary", "lex_imaginary_model", (), ("source.now", "start"),
          evidence="(known.skip_byte.result, known.skip_byte.ensures.model, grind default_tactic, known.end_of_number.ensures.model)")


def number_float(target):
    args = ("source.now", "start")
    signature = "(source: &[u8], start: usize) -> Result<usize, LexError>"
    digit = "known.byte_at.result, known.is_digit.result, known.byte_at.ensures.model, known.is_digit.ensures.model"
    groups = "known.scan_groups-end.result, known.scan_groups-end.ensures.model"
    error = f"inl (known.if-is_digit.is, ({groups}, inl (known.in_err-end.field-0, known.in_err-end.is, refl)))"
    fraction = {
        "-in_err-end": f"({digit}, {error})",
        "": f"""({digit}, elim known.if-is_digit.branch [
        | inl taken ↦ inl (taken.if-is_digit.is, (taken.scan_groups-end.result, taken.scan_groups-end.ensures.model,
            inr (known.if-is_digit.end, grind only (taken.in_ok-end.is, taken.end-is), known.lex_exponent.ensures.model)))
        | inr skipped ↦ inr (skipped.if-is_digit.is, grind only (skipped.end-is, known.lex_exponent.ensures.model))
    ])""",
    }
    paths(target, "lexer/number", "lex_fraction", "fn lex_fraction" + signature,
          "NumberFloat", "Fraction", "lex_fraction_model", ("-in_err-end",), args, evidence=fraction)
    skip = "known.skip_byte-after.result, known.skip_byte-after.ensures.model"
    sign = "known.skip_byte-digits.result, known.skip_byte-digits.ensures.model"
    cases = {
        "-in_err-end": error,
        "-then-is_digit": f"""inl (known.if-is_digit.is, ({groups},
            inr (known.in_ok-end.field-0, known.in_ok-end.is, known.lex_imaginary-then-is_digit.ensures.model)))""",
        "-then-digits-after": "inr (known.if-is_digit.is, inl (grind only known.if-digits-after.is, grind default_tactic))",
        "": "inr (known.if-is_digit.is, inr (grind only known.if-digits-after.is, grind default_tactic, known.end_of_number.ensures.model))",
    }
    exponent = {k: f"""({skip}, inr (grind only known.if-after-start.is,
        ({sign}, ({digit}, {v}))))""" for k, v in cases.items()}
    exponent["-then-after-start"] = f"({skip}, inl (grind only known.if-after-start.is, known.lex_imaginary.ensures.model))"
    paths(target, "lexer/number", "lex_exponent", "fn lex_exponent" + signature,
          "NumberFloat", "Exponent", "lex_exponent_model", tuple(k for k in exponent if k), args, evidence=exponent)


def number_base(target):
    args = ("source.now", "start")
    prefix = "known.skip_byte-first.result, known.skip_byte-first.ensures.model"
    radix = "known.byte_at.result, known.in_radix.result, known.byte_at.ensures.model, known.in_radix.ensures.model"
    groups = "known.scan_groups-end.result, known.scan_groups-end.ensures.model"
    error = "inl (known.in_err-end.field-0, known.in_err-end.is, refl)"
    digit = "known.byte_at-2.result, known.is_digit.result, known.byte_at-2.ensures.model, known.is_digit.ensures.model"
    start = "known.in_ok-end.field-0, known.in_ok-end.is"
    first = "-then-not-in_radix"
    prefixed = {first: f"({prefix}, ({radix}, inr (known.if-not-in_radix.is, grind default_tactic)))"}
    for key, way in (
        ("-in_err-end", error),
        ("-then-is_digit", f"inr ({start}, ({digit}, inl (known.if-is_digit.is, grind default_tactic)))"),
        ("", f"""inr ({start}, ({digit}, inr (known.if-is_digit.is,
            (grind default_tactic, known.end_of_number.ensures.model))))"""),
    ):
        prefixed[key] = f"""({prefix}, ({radix}, inl (known.if-not-in_radix.is,
        ({groups}, {way}))))"""
    paths(target, "lexer/number", "lex_prefixed",
          "fn lex_prefixed(source: &[u8], start: usize, radix: Radix) -> Result<usize, LexError>",
          "NumberBase", "Prefixed", "lex_prefixed_model", tuple(k for k in prefixed if k), (*args, "radix"),
          evidence=prefixed)
    test = "known.byte_at.result, known.is_float_tail.result, known.byte_at.ensures.model, known.is_float_tail.ensures.model"
    decimal = {"-in_err-end": f"(known.requires, ({groups}, {error}))"}
    rejected = """inr (known.if-not-is_float_tail.is, (known.element-source.value, known.element-source.is,
        inr (grind only known.if-source-eq48.is, inr (grind only (known.only_zeros.ensures.model,
            known.if-not-only_zeros.is), grind default_tactic))))"""
    decimal["-then-not-only_zeros"] = f"(known.requires, ({groups}, inr ({start}, ({test}, {rejected}))))"
    for key, case in (("-then-after-end", "inl (grind only known.if-after-end.is, known.lex_fraction.ensures.model)"),
                      ("", "inr (grind only known.if-after-end.is, known.lex_exponent.ensures.model)")):
        more = f"(known.skip_byte-after.result, known.skip_byte-after.ensures.model, {case})"
        branch = f"""elim known.not-then-not-is_float_tail.branch [
        | inl float ↦ inl (float.if-not-is_float_tail.is, {more})
        | inr integer ↦ elim integer [
          | inl plain ↦ inr (plain.if-not-is_float_tail.is, (plain.element-source.value, plain.element-source.is,
              inl (grind only plain.if-source-eq48.is, {more})))
          | inr zeros ↦ inr (zeros.if-not-is_float_tail.is, (zeros.element-source.value, zeros.element-source.is,
              inr (grind only zeros.if-source-eq48.is,
                  inl (grind only (zeros.only_zeros.ensures.model, zeros.if-not-only_zeros.is), {more}))))
        ]
    ]"""
        decimal[key] = f"(known.requires, ({groups}, inr ({start}, ({test}, {branch}))))"
    paths(target, "lexer/number", "lex_decimal", "fn lex_decimal(source: &[u8], start: usize) -> Result<usize, LexError>",
          "NumberBase", "Decimal", "lex_decimal_model", tuple(k for k in decimal if k), args, evidence=decimal)


def number_start(target):
    head = "known.requires, known.element-source.value, known.element-source.is"
    prefix = """elim known.if-first-eq48.branch [
        | inl mark ↦ inl (grind only mark.if-first-eq48.is, mark.byte_at.result, mark.byte_at.ensures.model,
            grind only (mark.radix-is, mark.prefix_radix-radix.ensures.model),
            grind only (mark.radix-is, mark.byte_at.ensures.value, mark.prefix_radix-radix.ensures.value))
        | inr plain ↦ inr (grind only plain.if-first-eq48.is, grind only plain.radix-is)
    ]"""
    choose = """elim known.match-radix.branch [
        | inl radix ↦ inl (radix.in-Some.field-0, radix.in-Some.is,
            grind only (radix.value-is, radix.lex_prefixed.ensures.model))
        | inr plain ↦ inr (plain.in-None.is, grind only (plain.value-is, plain.lex_decimal.ensures.model))
    ]"""
    paths(target, "lexer/number", "lex_number",
          "pub(crate) fn lex_number(source: &[u8], start: usize) -> Result<usize, LexError>",
          "NumberStart", "Number", "lex_number_model", ("-then-first-eq46",), ("source.now", "start"),
          evidence={
              "-then-first-eq46": f"({head}, inl (grind only known.if-first-eq46.is, known.lex_fraction.ensures.model))",
              "": f"({head}, inr (grind only known.if-first-eq46.is, (known.if-first-eq48.radix, {prefix}, {choose})))",
          })


def xid_selection(target):
    for role in ("start", "continue"):
        function = f"xid_{role}"
        signature = f"pub(super) fn {function}(code: u32) -> &'static [(u32, u32)]"
        paths(target, "lexer/xid", function, signature, "XidSelection", role.title(), f"{function}_model", (),
              ("code",), result="result.now")


def scan_prefix(target):
    module = "Rattle.seedbed_python.specs.PrefixScan"
    file = target / "proofs/Invariants.antt"
    old = "loop-pos = λ now. StringPrefix now.source.now now.args.start now.pos now.seen;"
    new = old[:-1] + " ×\n      TrackPrefix now.source.now now.args.start now.pos now.seen;"
    file.write_text(f"from {module} use Track as TrackPrefix\n" + link.replace_once(file.read_text(), old, new))
    read = """known.prefix_letter-letter.result
        known.loop-pos.invariant.1
        (known.element-source.value, grind default_tactic, known.element-source.is, known.prefix_letter-letter.ensures.model)"""
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    goal = "lexer-string-scan_prefix-loop-pos"
    text = link.replace_once(text, f"{goal}-init known = grind\n",
                             f"{goal}-init known = (grind, prefix_begin known.args.source.now known.args.start)\n")
    text = link.replace_once(text, f"{goal}-preserved known = grind with_elements\n",
                             f"""{goal}-preserved known = (grind with_elements,
    prefix_more known.args.source.now known.args.start known.loop-pos.pos known.loop-pos.seen
        known.pos.result known.seen.result {read}
        (grind only (known.if-letter-eq0.is, known.if-seen-ne0.is)) known.pos.is known.seen.is)
""")
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(text, needs, f"from {module} use prefix_begin, prefix_more\n{needs}"))
    signature = "pub(crate) fn scan_prefix(source: &[u8], start: usize) -> (usize, u8)"
    paths(target, "lexer/string", "scan_prefix", signature, "PrefixScan", "Scan", "prefix_end",
          ("-then-seen-ne0",), ("source.now", "start"), witnesses=("loop-pos.invariant.1",), evidence={
              "-then-seen-ne0": """(inr (known.prefix_letter-letter.result,
        (known.element-source.value, grind default_tactic, known.element-source.is, known.prefix_letter-letter.ensures.model),
        grind only known.after-if-letter-eq0-2.branch))""",
              "": "(inl (grind default_tactic))",
          })


def scan_name(target):
    module = "Rattle.seedbed_python.specs.ScanName"
    file = target / "proofs/Invariants.antt"
    old = "NamePrefix now.source.now now.args.start now.pos;"
    new = old[:-1] + " ×\n      TrackName now.source.now now.args.start now.pos;"
    file.write_text(f"from {module} use Track as TrackName\n" + link.replace_once(file.read_text(), old, new))
    prefix = """known.element-source.value, known.continuation_class-class.result,
        grind with_elements, known.element-source.is, known.continuation_class-class.ensures.model"""
    width = "known.continue_width-width.ensures.model"
    stopped = f"(grind only ({width}, known.if-width-eq0.is))"
    wide = "inr (inr (grind with_elements, grind with_elements, {}))"
    args = ("source.now", "start")
    paths(target, "lexer/name", "scan_name", "pub(crate) fn scan_name(source: &[u8], start: usize) -> usize",
          "ScanName", "Scan", "scan_stop", ("-then-class-eq0", "-then-width-eq0"), args,
          witnesses=("loop-pos.invariant.3",), evidence={
              "-then-class-eq0": f"(inl ({prefix}, inr (inl (grind default_tactic, refl))))",
              "-then-width-eq0": f"(inl ({prefix}, {wide.format(stopped)}))",
              "": "(inr (grind default_tactic))",
          })
    lib = target / "proofs/Identifier.antt"
    needs = "use Rattle.seedbed_python.crate.needs {𝓁} as needs\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use scan_begin, scan_more\n{needs}")
    inputs = "known.args.source.now known.args.start"
    advance = f"scan_more {inputs} known.loop-pos.pos known.pos.result"
    for ending, proof in (
        ("init", f"scan_begin {inputs}"),
        ("preserved", f"""{advance} 1 known.loop-pos.invariant.3
        ({prefix}, inl (grind with_elements, refl)) (grind) (grind with_elements) (grind with_elements)"""),
        ("preserved-2", f"""{advance} known.continue_width-width.result known.loop-pos.invariant.3
        ({prefix}, {wide.format(width)}) (grind with_elements) (grind with_elements) (grind with_elements)"""),
    ):
        goal = f"lexer-name-scan_name-loop-pos-{ending} known =\n"
        body = text.split(goal, 1)[1].split("\n\n", 1)[0]
        if not body.endswith(")"):
            raise SystemExit(f"expected a tuple for {goal}")
        text = link.replace_once(text, goal + body, goal + body[:-1] + f",\n      {proof})")
    lib.write_text(text)


def lex_name(target):
    signature = "pub(crate) fn lex_name(source: &[u8], start: usize) -> Result<usize, LexError>"
    paths(target, "lexer/name", "lex_name", signature, "LexName", "Lex", "lex_name_model",
          ("-then-width-eq0",), ("source.now", "start"),
          witnesses=("start_width-width.result", "start_width-width.ensures.model"), evidence={
              "-then-width-eq0": "(inl (grind only known.if-width-eq0.is, refl))",
              "": """(inr (grind only known.if-width-eq0.is, grind default_tactic,
        known.scan_name.result, known.scan_name.ensures.model, refl))""",
          })


def scalar_keys(source, function, labels):
    body = source.split(f"fn {function}(", 1)[1].split("\n}", 1)[0]
    result = r"\(b'(.)', width, b'(.)'\)" if function == "future_pair" else r"b'(.)'"
    groups = re.findall(r"matches!\(\s*code,\s*([\dxA-Fa-f_\s|]+)\)\s*\{\s*return " + result + ";", body)
    if ["".join(label) for _, *label in groups] != list(labels):
        raise ValueError(f"unexpected {function} cases")
    return [[int(key, 0) for key in keys.split("|")] for keys, *_ in groups]


CONSTANT_LETTERS = "NoneTuFl"
FUTURE_LETTERS = "LU_bcdfghimptvwy"
FUTURE_PAIRS = ("iv", "vi", "st")


def conversion_keys(source):
    text = "from Prim.Native.Nat use ℕ\nfrom RattleGenerated.Prelude use List, [], ◌∷◌\n"
    groups = scalar_keys(source, "conversion_scalar", "ars")
    for keys, name in zip(groups, ("ascii", "repr", "str"), strict=True):
        codes = " ∷ ".join(map(str, keys))
        text += f"\nabbrev pub {name}_keys : List ℕ\n{name}_keys = {codes} ∷ []\n"
    for function, labels, name in (("constant_scalar", CONSTANT_LETTERS, "constants"),
                                   ("future_scalar", FUTURE_LETTERS, "features"),
                                   ("future_pair", FUTURE_PAIRS, "pairs")):
        groups = scalar_keys(source, function, labels)
        kind = "(ℕ × ℕ)" if function == "future_pair" else "ℕ"
        text += f"\nabbrev pub {name} : List ({kind} × List ℕ)\n{name} =\n"
        for label, keys in zip(labels, groups, strict=True):
            codes = " ∷ ".join(map(str, keys))
            value = ord(label) if len(label) == 1 else (ord(label[0]), ord(label[1]))
            text += f"    ({value}, {codes} ∷ []) ∷\n"
        text += "    []\n"
    return text


def link_scalar(target, function, labels, model, proof, fallback):
    source = (target / "src/lexer/name.rt").read_text()
    groups = scalar_keys(source, function, labels)

    def number(index):
        return f"-{index + 1}" if index else ""

    def scalar_case(index, matched):
        if index == len(groups):
            return fallback
        suffix = number(index)
        branch = f"known.matches!match-code{suffix}.branch"
        impossible = f"absurd (grind only (way.value-is, known.if-matches{suffix}.is))"
        if index == matched:
            first = groups[index][0]
            return f"""inl (elim {branch} [
          | inl way ↦ way.matches!in_{first}.is
          | inr way ↦ {impossible} ], refl)"""
        other = f"-code{number(index - 1)}" if index else ""
        return f"""inr (elim {branch} [
          | inl way ↦ {impossible}
          | inr way ↦ way.matches!in_default{other}.is ], {scalar_case(index + 1, matched)})"""

    branches = tuple(f"-then-matches{number(i)}" for i in range(len(groups)))
    if function == "future_pair":
        signature = "fn future_pair(code: u32, first: u8, width: usize) -> (u8, usize, u8)"
        args = ("code", "first", "width")
    else:
        signature = f"fn {function}(code: u32, first: u8) -> u8"
        args = ("code", "first")
    paths(target, "lexer/name", function, signature, "ConversionScalar", model, proof, branches, args,
          evidence={suffix: f"({scalar_case(0, i)})" for i, suffix in enumerate((*branches, ""))})


def link_letter(target, name, model, proof):
    result = "(u8, usize, u8)" if name == "future" else "(u8, usize)"
    child = "future_pair" if name == "future" else f"{name}_scalar"
    signature = f"pub(crate) fn {name}_letter(source: &[u8], start: usize) -> {result}"
    paths(target, "lexer/name", f"{name}_letter", signature, "ConversionLetter", model, proof,
          ("-then-first-lt128",), ("source.now", "start"),
          witnesses=("byte_at-first.result", "byte_at-first.ensures.model"), evidence={
              "-then-first-lt128": "(inl (grind only known.if-first-lt128.is, refl))",
              "": f"""(inr (grind only known.if-first-lt128.is, known.decode.result, known.decode.ensures.model,
        elim known.match-decode.branch [
          | inl way ↦ (Some way.in-Some.field-0, way.in-Some.is,
              (way.{child}.result, way.{child}.ensures.model, way.value-is))
          | inr way ↦ (None, way.in-None.is, way.value-is) ]))""",
          })


def conversion_letter(target):
    source = (target / "src/lexer/name.rt").read_text()
    (target / "specs/ConversionKeys.antt").write_text(conversion_keys(source))
    link_scalar(target, "conversion_scalar", "ars", "Scalar", "scalar_model", "refl")
    link_letter(target, "conversion", "Letter", "letter_model")


def constant_letter(target):
    link_scalar(target, "constant_scalar", CONSTANT_LETTERS, "Constant", "constant_scalar_model",
                "known.conversion_scalar.ensures.model")
    link_letter(target, "constant", "ConstantLetter", "constant_letter_model")


def future_letter(target):
    link_scalar(target, "future_scalar", FUTURE_LETTERS, "Future", "future_scalar_model",
                "known.constant_scalar.ensures.model")
    link_scalar(target, "future_pair", FUTURE_PAIRS, "FuturePair", "future_pair_model",
                "(known.future_scalar.result, known.future_scalar.ensures.model, refl)")
    link_letter(target, "future", "FutureLetter", "future_letter_model")



def name_widths(target):
    for role, name in (("start", "Initial"), ("continue", "Subsequent")):
        function = f"{role}_width"
        signature = f"fn {function}(source: &[u8], pos: usize) -> usize"
        decoded = "known.decode-code.result, known.decode-code.ensures.model"
        paths(target, "lexer/name", function, signature, "NameWidth", name, f"{name.lower()}_width",
              ("-then-byte-lt128", "-else-decode"), ("source.now", "pos"),
              witnesses=("element-source.value", "requires", "element-source.is"),
              evidence={
                  "-then-byte-lt128": f"""(inl (grind only known.if-byte-lt128.is, known.is_name_{role}.result,
        known.is_name_{role}.ensures.model, grind only known.from.ensures.value))""",
                  "-else-decode": f"""(inr (grind only known.if-byte-lt128.is, {decoded},
        None, known.in-None.is, refl))""",
                  "": f"""(inr (grind only known.if-byte-lt128.is, {decoded},
        Some known.in-Some.field-0, known.in-Some.is, (known.xid_{role}.result.now, known.in_ranges.result,
        known.xid_{role}.ensures.model, known.in_ranges.ensures.model, grind only known.if-in_ranges.branch)))""",
              })


def range_search(target):
    paths(target, "lexer/name", "in_ranges", "fn in_ranges(ranges: &[(u32, u32)], code: u32) -> bool",
          "RangeSearch", "Search", "search_model", ("-else-code-range",), ("ranges.now", "code"))


def utf8_bytes(target):
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    table = "lexer-name-CONTINUATION_CLASS-value"
    lib.write_text(link.replace_once(lib.read_text(), needs,
                                     f"from Rattle.seedbed_python.crate.contracts use {table}\n{needs}"))
    paths(target, "lexer/name", "continuation_class", "fn continuation_class(byte: u8) -> u8",
          "ByteTests", "Class", "class_model", (), ("byte",),
          evidence=f"({table} {{𝓁}}) known.from.result known.element-value.is known.ranges.byte "
                   "refl (grind only known.from.ensures.value)")
    paths(target, "lexer/name", "payload", "fn payload(byte: u8) -> u32",
          "Utf8Bytes", "Payload", "payload_model", (), ("byte",), witnesses=("requires",))
    paths(target, "lexer/name", "second_in_range", "fn second_in_range(first: u8, second: u8) -> bool",
          "Utf8Bytes", "Second", "second_model", (), ("first", "second"))
    paths(target, "lexer/encoding", "has_byte_order_mark", "pub(crate) fn has_byte_order_mark(source: &[u8]) -> bool",
          "Utf8Bytes", "Bom", "bom_model", (), ("source.now",))


def decode_widths(target):
    rows = [row for row in link.UTF8 if row[0] in link.EARLY_DECODER_RETURNS]
    link.connect(target, "Widths", "name", rows, alias="widths")
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "Prelude use inl, inr", "Prelude use inl, inr, Some, None"))
    paths(target, "lexer/name", "decode", "pub(crate) fn decode(source: &[u8], pos: usize) -> Option<(u32, usize)>",
          "Decode", "Exact", "decode_model", (), ("source.now", "pos"),
          witnesses=("byte_at-first.result", "byte_at-first.ensures.model"),
          evidence="(grind only known.after-if-first-ge194.branch)")


def source_text(target):
    module = link.attach(target, "TextCheck", "encoding", [("check_text", "Exact", "check_text_model", "source.now")],
                         "textcheck")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use check_text_model\n{needs}")
    check = "lexer-encoding-check_text-returns"
    for branch, result, witness in (
        ("", "(Ok tt)", "grind with_elements"),
        ("-in_err-pos", "(Err known.in_err-pos.field-0)", f"({check}-in_err-pos known).1"),
    ):
        goal = f"{check}{branch}-clause-model"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = check_text_model known.args.source.now {result} ({witness})
"""
    lib.write_text(text)


def token_startup(target):
    module = "Rattle.seedbed_python.specs.TokenStartup"
    lexer = target / "src/lexer.rt"
    header = "#[total]\npub fn tokenize(source: &[u8]) -> Result<Vec<Token>, LexError>\n"
    anchor = "\n{\n    check_text(source)?;"
    whole = "Rattle.seedbed_python.specs.Whole"
    clause = "\n    ensures startup_model { whole.Public source.now result }"
    text = link.replace_once(lexer.read_text(), header, f"ghost {{ use {whole} as whole }};\n\n{header}")
    lexer.write_text(link.replace_once(text, anchor, clause + anchor))
    file = target / "proofs/Invariants.antt"
    file.write_text(f"from {module} use Track\n" + file.read_text())
    begin = """enter_loop known.args.source.now known.in_ok-state.field-0
      known.check_text.result known.start_state-state.result
      known.check_text.ensures.model known.start_state-state.ensures.model
      (grind only known.in_ok-check_text.is) (grind only known.in_ok-state.is)
      (grind only (known.check_text.ensures.value, known.in_ok-check_text.is))
      (grind only (known.start_state-state.ensures.value, known.in_ok-state.is))"""
    passed = """keep_entry known.args.source.now known.loop-state.state known.borrow-lex_step.new
      known.loop-state.invariant.0 (grind default_tactic) known.lex_step.ensures.levels
      (grind default_tactic) (grind only (known.lex_step.ensures.model, known.in_ok-lex_step.is))"""
    native_batch.track_loop(target, "tokenize", begin, passed)
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = f"from {module} use enter_loop, keep_entry, stopped, finished, start_failure, verified_tokens, encoding_failure\n"
    imports += f"from {whole} use attach as public_tokens\n"
    imports += "from Rattle.seedbed_python.specs.TokenErrors use text_failure\n"
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    returns = "returns"
    suffix = "-clause-startup_model"
    loop = "known.args.source.now known.loop-state.state _ known.loop-state.invariant.0"
    proofs = {
        returns + "-in_err-check_text" + suffix: """verified_tokens _ _ (text_failure known.args.source.now known.in_err-check_text.field-0
      known.check_text.result known.check_text.ensures.model (grind only known.in_err-check_text.is))
      (λ accepted. absurd (grind only (known.check_text.ensures.value.0, known.in_err-check_text.is, accepted.0)))""",
        returns + "-in_err-state" + suffix: """verified_tokens _ _ (start_failure known.args.source.now known.in_err-state.field-0
      known.check_text.result known.start_state-state.result
      known.check_text.ensures.model known.start_state-state.ensures.model
      (grind only known.in_ok-check_text.is) (grind only known.in_err-state.is))
      (encoding_failure known.args.source.now known.in_err-state.field-0
        (grind only (known.start_state-state.ensures.value, known.in_err-state.is)))""",
        returns + "-in_err-lex_step" + suffix: """stopped known.args.source.now known.loop-state.state
      known.borrow-lex_step.new known.in_err-lex_step.field-0 known.loop-state.invariant.0
      (grind default_tactic) (grind only (known.lex_step.ensures.model, known.in_err-lex_step.is))""",
        returns + suffix: f"finished {loop}\n      known.finish.ensures.model (grind default_tactic)",
    }
    for ending, proof in proofs.items():
        goal = f"lexer-tokenize-{ending}"
        if ending.startswith(returns):
            proof = f"""public_tokens known.args.source.now _ known.ranges.source-items
      (grind only (known.ranges.source-length, known.wide_words.address_space))
      ({proof})"""
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known =
    {proof}
"""
    lib.write_text(text)


def declaration_runs(target):
    paths(target, "lexer/encoding", "in_run", "fn in_run(byte: u8, run: Run) -> bool",
          "Runs", "Test", "in_run_model", (), ("byte", "run"))
    paths(target, "lexer/encoding", "scan_run", "fn scan_run(source: &[u8], start: usize, run: Run) -> usize",
          "Runs", "Scan", "scan_run_model", (), ("source.now", "start", "run"))
    paths(target, "lexer/encoding", "at_coding", "fn at_coding(source: &[u8], pos: usize) -> bool",
          "Marker", "Test", "at_coding_model", ("-then-sub-lt7",), ("source.now", "pos"), witnesses=("requires",))
    signature = "fn declared_name(source: &[u8], start: usize, end: usize) -> Option<(usize, usize)>"
    paths(target, "lexer/encoding", "declared_name", signature, "First", "Declared", "declared_model",
          ("-then-name_end-begin", "-then-source-ne35"), ("source.now", "start", "end"))
    paths(target, "lexer/encoding", "blank_or_comment", "fn blank_or_comment(source: &[u8], start: usize) -> bool",
          "Second", "Blank", "blank_model", (), ("source.now", "start"))
    signature = "fn second_line_name(source: &[u8], start: usize, first_end: usize) -> Option<(usize, usize)>"
    paths(target, "lexer/encoding", "second_line_name", signature, "Second", "Next", "second_line_model",
          ("-then-first_end-len",), ("source.now", "start", "first_end"))
    signature = "pub(crate) fn check_declaration(source: &[u8], start: usize, marked: bool) -> Result<(), LexError>"
    paths(target, "lexer/encoding", "check_declaration", signature, "EncodingNames", "Check", "declaration_model",
          (), ("source.now", "start", "marked"), witnesses=("match-declared_name.found",),
          evidence="""(known.scan_run-first_end.result, known.scan_run-first_end.ensures.value,
        grind only (known.declared_name.ensures.selection, known.match-declared_name.branch))
    (grind only known.match-found.branch)""")


def lexer_start(target):
    paths(target, "lexer", "start_state", "fn start_state(source: &[u8]) -> Result<Lexer, LexError>",
          "LexerStart", "Start", "lexer_start_model",
          ("-in_err-check_declaration", "-in_err-check_declaration-2", "-then-not-has_byte_order_mark"),
          ("source.now",))


def implicit_line(target):
    paths(target, "lexer", "ends_inside_a_line", "fn ends_inside_a_line(source: &[u8]) -> bool",
          "Implicit", "End", "terminator_model", (), ("source.now",))


def contexts(target):
    file = "lexer/interpolated_string"
    paths(target, file, "top", "pub(crate) fn top(state: &Lexer) -> Option<Context>",
          "Contexts", "Top", "context_model", ("-then-level-len",), ("state.now",))
    paths(target, file, "strings_closed", "pub(crate) fn strings_closed(state: &Lexer) -> Result<(), LexError>",
          "Contexts", "Closed", "strings_closed_model", (), ("state.now",),
          witnesses=("top.result", "top.ensures.model"))
    paths(target, file, "text_context", "pub(crate) fn text_context(state: &Lexer) -> Option<Context>",
          "TextContext", "Text", "text_model", (), ("state.now",),
          evidence="(known.top.result, known.top.ensures.model, grind default_tactic)")


def field_context(target):
    file = "lexer/interpolated_string"
    paths(target, file, "is_field", "fn is_field(context: Context) -> bool",
          "FieldContext", "IsField", "is_field_model", (), ("context",))
    paths(target, file, "at_field_level", "fn at_field_level(context: Context, depth: usize) -> Option<Context>",
          "FieldContext", "Level", "at_level_model", (), ("context", "depth"),
          witnesses=("is_field.result", "is_field.ensures.model"))
    paths(target, file, "field_context", "fn field_context(state: &Lexer) -> Option<Context>",
          "FieldContext", "Field", "field_model", (), ("state.now",),
          witnesses=("top.result", "top.ensures.model"))


def replace_contexts(target):
    file = "lexer/interpolated_string"
    paths(target, file, "with_part", "fn with_part(context: Context, depth: usize, fields: usize, part: Part) -> Context",
          "ReplaceContext", "Change", "change_model", (), ("context", "depth", "fields", "part"))
    paths(target, file, "unterminated", "fn unterminated(context: Context) -> LexError",
          "ReplaceContext", "Unterminated", "unterminated_model", (), ("context",))
    paths(target, file, "replace_top", "fn replace_top(state: &mut Lexer, context: Context)",
          "ReplaceContext", "Replace", "replace_model", (), ("state.old", "state.new", "context"), unit=True)


def save_stacks(target):
    paths(target, "lexer/indentation", "save_indent", "fn save_indent(state: &mut Lexer)",
          "Saves", "Indent", "save_indent_model", (), ("state.old", "state.new"), unit=True,
          witnesses=("requires",))
    paths(target, "lexer/interpolated_string", "save_context", "fn save_context(state: &mut Lexer, context: Context)",
          "Saves", "Context", "save_context_model", (), ("state.old", "state.new", "context"), unit=True,
          witnesses=("requires",))


def columns(target):
    file = "lexer/indentation"
    paths(target, file, "advance", "fn advance(column: Column, byte: u8, pos: usize) -> Result<Column, LexError>",
          "Columns", "Advance", "advance_model", ("-then-tab_as_one-gt2147483647", "-then-byte-eq12"),
          ("column", "byte", "pos"))
    paths(target, file, "final_column", "fn final_column(scan: Scan) -> Column",
          "Columns", "Final", "final_model", (), ("scan",))


def scan_step(target):
    paths(target, "lexer/indentation", "scan_step",
          "fn scan_step(source: &[u8], scan: Scan) -> Result<Scan, LexError>",
          "LeadStep", "Step", "step_model", ("-then-source-eq92", "-in_err-end", "-in_err-column"),
          ("source.now", "scan"), witnesses=("requires",))


def leading(target):
    module = "Rattle.seedbed_python.specs.Leading"
    file = target / "proofs/Invariants.antt"
    old = "loop-scan = λ now. now.args.start ≤ now.scan.line"
    new = """loop-scan = λ now. TrackScan now.source.now now.args.start now.scan ×
      now.args.start ≤ now.scan.line"""
    file.write_text(f"from {module} use Track as TrackScan\n" + link.replace_once(file.read_text(), old, new))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use enter_scan, keep_scan\n{needs}")
    proofs = {
        "init": """enter_scan known.args.source.now known.args.start known.width.result _ (grind default_tactic)
        (grind default_tactic) (grind default_tactic)
        (λ i low high. known.space_prefix-end.ensures.value.3 i low
            (grind only (high, known.width.is, known.space_prefix-end.ensures.value.0)))
        (grind only (known.ranges.source-length, known.wide_words.address_space))""",
        "preserved": """keep_scan known.args.source.now known.args.start known.loop-scan.scan known.in_ok-scan.field-0
        known.scan_step-scan.result known.loop-scan.invariant.0 known.scan_step-scan.ensures.model
        (grind default_tactic)""",
    }
    for ending, proof in proofs.items():
        goal = f"lexer-indentation-scan_indentation-loop-scan-{ending}"
        start = f"{goal} known =\n    ("
        text = link.replace_once(text, start, f"{start}{proof},\n      ")
    lib.write_text(text)
    evidence = {"": """(inl (refl, elim known.not-then-end-len.branch [
        | inl way ↦ inl (grind default_tactic)
        | inr way ↦ inr (grind default_tactic)
    ]))""",
                "-in_err-scan": "(inr (known.in_err-scan.field-0, refl, grind default_tactic, grind default_tactic))"}
    paths(target, "lexer/indentation", "scan_indentation",
          "fn scan_indentation(source: &[u8], start: usize) -> Result<Scan, LexError>",
          "Leading", "Checked", "leading_model", ("-in_err-scan",), ("source.now", "start"),
          witnesses=("loop-scan.scan", "loop-scan.invariant.0"), evidence=evidence)


def line_start(target):
    signature = "pub(crate) fn lex_line_start(source: &[u8], state: &mut Lexer) -> Result<(), LexError>"
    prefix = "(Ok known.in_ok-scan.field-0, known.in_ok-scan.is, "
    choice = prefix + """inr (grind default_tactic, (known.final_column-column.result,
        known.final_column-column.ensures.model, """
    evidence = {
        "-in_err-scan": "(Err known.in_err-scan.field-0, known.in_err-scan.is, grind default_tactic)",
        "-then-next-eq35": prefix + "inl (grind default_tactic))",
        "-then-tab_to_eight-tab_to_eight": choice + "inl (grind default_tactic, known.lex_indent.ensures.model))))",
        "": choice + "inr (grind default_tactic, known.lex_dedents.ensures.model.1))))",
    }
    paths(target, "lexer/indentation", "lex_line_start", signature, "LineStart", "Checked", "line_start_model",
          ("-in_err-scan", "-then-next-eq35", "-then-tab_to_eight-tab_to_eight"),
          ("source.now", "state.old", "state.new"), recursive=True,
          witnesses=("scan_indentation-scan.result", "scan_indentation-scan.ensures.model"), evidence=evidence)


def indent(target):
    signature = "fn lex_indent(state: &mut Lexer, column: Column, start: usize, end: usize) -> Result<(), LexError>"
    cases = {
        "-then-levels-ge99": "(inl (grind default_tactic))",
        "-then-tab_as_one-tab_as_one": "(inr (inl (grind default_tactic)))",
        "": """(inr (inr (grind, grind, refl, known.borrow-save_indent.new,
        known.save_indent.ensures.model, known.push.ensures.model)))""",
    }
    paths(target, "lexer/indentation", "lex_indent", signature, "Indent", "Lex", "indent_model",
          tuple(key for key in cases if key), ("state.old", "state.new", "column", "start", "end"), evidence=cases)


def restore_indent(target):
    paths(target, "lexer/indentation", "restore_indent", "fn restore_indent(state: &mut Lexer)",
          "Restore", "Restore", "restore_model", ("-then-levels-eq0",), ("state.old", "state.new"),
          unit=True, recursive=True)


def indentation_context(target):
    source = target / "src/lexer/indentation.rt"
    text = source.read_text()
    clause = """    ensures context {
        (state.new.context_levels ≡ state.old.context_levels) × (state.new.contexts ≡ state.old.contexts)
    }
"""
    for name in ("save_indent", "restore_indent", "lex_indent", "lex_dedents", "lex_line_start"):
        start = text.index(f"fn {name}(")
        end = text.index("\n{\n", start) + 1
        text = text[:end] + clause + text[end:]
    source.write_text(text)


def dedent_loop(target):
    module = "Rattle.seedbed_python.specs.DedentLoop"
    file = target / "proofs/Invariants.antt"
    old = "loop-state = λ now. Dedents now.args.state.old.tokens"
    new = """loop-state = λ now. TrackDedents now.args.state.old now.state.old now.args.column now.args.at ×
      (now.state.old.context_levels ≡ now.args.state.old.context_levels) ×
      (now.state.old.contexts ≡ now.args.state.old.contexts) ×
      Dedents now.args.state.old.tokens"""
    file.write_text(f"from {module} use TrackDedents\n" + link.replace_once(file.read_text(), old, new))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = f"from {module} use enter_dedents, pop_indent\n"
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    proofs = {
        "init": "enter_dedents known.args.state.old known.args.column known.args.at",
        "preserved": """pop_indent known.args.state.old known.loop-state.state known.borrow-restore_indent.new
        known.borrow-push.new known.args.column known.args.at known.loop-state.invariant.0
        known.restore_indent.ensures.model known.push.ensures.model (grind default_tactic)""",
    }
    for ending, proof in proofs.items():
        goal = f"lexer-indentation-lex_dedents-loop-state-{ending}"
        start = f"{goal} known =\n    ("
        text = link.replace_once(text, start, f"{start}{proof},\n      grind default_tactic, grind default_tactic,\n      ")
    lib.write_text(text)


def dedents(target):
    signature = "pub(crate) fn lex_dedents(state: &mut Lexer, column: Column, at: usize) -> Result<(), LexError>"
    paths(target, "lexer/indentation", "lex_dedents", signature, "Dedents", "Checked", "dedent_model",
          ("-then-tab_to_eight-tab_to_eight", "-then-tab_as_one-tab_as_one"),
          ("state.old", "state.new", "column", "at"), recursive=True,
          witnesses=("loop-state.state", "loop-state.invariant.0"))


def finish(target):
    line = """(elim known.if-line_has_token.branch [
          | inl logical ↦ inl (grind only logical.if-line_has_token.is, grind default_tactic)
          | inr quiet ↦ inr (grind only quiet.if-line_has_token.is,
              elim quiet.if-ends_inside_a_line.branch [
                | inl add ↦ inl (grind only (quiet.ends_inside_a_line.ensures.model.1, add.if-ends_inside_a_line.is),
                    grind default_tactic, grind default_tactic)
                | inr skip ↦ inr (grind only (quiet.ends_inside_a_line.ensures.model.1, skip.if-ends_inside_a_line.is),
                    grind only (quiet.state-is, skip.state-is))
              ])
        ])"""
    later = f"""(inr (grind default_tactic, inr (grind default_tactic,
        known.if-line_has_token.state, known.borrow-lex_dedents.new, known.lex_dedents.result,
        {line},
        (grind default_tactic), (grind default_tactic),"""
    evidence = {
        "-in_err-strings_closed": "(inl (known.in_err-strings_closed.field-0, grind default_tactic, refl))",
        "-then-depth-gt0": "(inr (grind default_tactic, inl (grind default_tactic, grind default_tactic)))",
        "-in_err-lex_dedents": later + "\n        inl (known.in_err-lex_dedents.field-0, grind default_tactic, refl))))",
        "": later + """
        inr (known.borrow-push-2.new, grind default_tactic, grind default_tactic, refl, grind default_tactic))))""",
    }
    paths(target, "lexer", "finish", "fn finish(source: &[u8], mut state: Lexer) -> Result<Vec<Token>, LexError>",
          "Finish", "Checked", "finish_lexer", tuple(branch for branch in evidence if branch), ("source.now", "state"),
          witnesses=("strings_closed.result", "strings_closed.ensures.model"), recursive=True, evidence=evidence)


def emission(target):
    args = ("state.old", "state.new", "kind")
    paths(target, "lexer", "push", "fn push(state: &mut Lexer, kind: TokenKind, start: usize, end: usize)",
          "Emission", "Push", "token_push", (), (*args, "start", "end"), unit=True)
    paths(target, "lexer", "emit", "fn emit(state: &mut Lexer, kind: TokenKind, end: usize)",
          "Emission", "Emit", "token_emit", (), (*args, "end"), unit=True,
          witnesses=("borrow-push.new", "push.ensures.model"))


def keyword_lookup(target, *, table=False):
    branches = ("-then-not-matches",)
    if table:
        branches += ("-then-from-len", "-then-source-hit")
    evidence = {suffix: f"(lexer-keywords-keyword-returns{suffix}-clause-classification known)"
                for suffix in (*branches, "")}
    paths(target, "lexer/keywords", "keyword",
          "pub(crate) fn keyword(source: &[u8], start: usize, end: usize) -> TokenKind",
          "KeywordLookup", "Keyword", "keyword_model", branches,
          ("source.now", "start", "end"), evidence=evidence)


def keyword_rules(target):
    branches = ("-in_err-descend", "-then-pos-len", "-then-not-matches")
    evidence = dict.fromkeys((*branches, ""), "(grind default_tactic)")
    evidence["-then-not-matches"] = "(grind_qf)"
    for word in ("pass", "break", "continue"):
        function = f"parse_{word}_stmt"
        signature = f"""pub(super) fn {function}(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId>"""
        paths(target, "parser/statement", function, signature, "KeywordRules", word.title(), word + "_stmt_model",
              branches, ("state.old", "state.new", "pos", "budget"), evidence=evidence)


def delete_stmt(target):
    tail = {"-then-not-at-2": "inr (grind default_tactic, inr (grind default_tactic))"}
    for suffix, tag, status, finish in (
        ("-in_err-targets_list", "Err", "in_err", "(refl, known.end-state)"),
        ("", "Ok", "in_ok", "known.finish.ensures.model"),
    ):
        branch = f"known.{status}-targets_list"
        store = f"""(known.borrow-add_list.new, {tag} {branch}.field-0,
              grind only (known.deref.ensures.value, {branch}.is, known.add_list-targets_list.ensures.model),
              {finish})"""
        tail[suffix] = f"""elim known.not-then-not-at.branch [
              | inl way ↦ inl (grind only (known.at-2.ensures.value, way.if-not-at-2.is), {store})
              | inr way ↦ inr (grind only (known.at-2.ensures.value, way.if-not-at-2.is),
                  inl (grind only (way.at-then-not-at.ensures.value, way.if-not-at-then-not-at.is), {store}))
            ]"""
    needed = "(ready (grind default_tactic))"
    child = f"known.parse_del_targets-found.ensures.gather {needed}.0 {needed}.1"
    facts = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for key, call in child_call("parse_del_targets", tail, child).items():
        facts[key] = f"(λ ready. inl (grind default_tactic, {call}))"
    cases = native_choices.descending(facts)
    paths(target, "parser/statement", "parse_del_stmt", pattern_signature("parse_del_stmt"),
          "DeleteStmt", "Delete", "delete_model", tuple(k for k in cases if k), MEMO_ARGS[:-1],
          recursive=True, label="action", evidence=cases)


def keyword_statement(target):
    source = target / "src/parser/statement.rt"
    guard = "    ensures model { guards.Model-statement-starts_keyword_statement state.now pos which result }"
    source.write_text(link.replace_once(source.read_text(), guard, guard + """
    ensures starts { (result ≡ true) ↔ guards.holds-statement-starts_keyword_statement state.now pos which }"""))
    signature = """fn keyword_statement(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordStatement,
) -> Step<NodeId>"""
    paths(target, "parser/statement", "keyword_statement", signature, "KeywordStatement", "Checked",
          "statement_model", ("-then-not-starts_keyword_statement",),
          ("source.now", "state.old", "state.new", "pos", "budget", "which"), recursive=True)
    paths(target, "parser/statement", "keyword_statement", signature, "KeywordCases", "Case",
          "keyword_case", ("-then-not-starts_keyword_statement",),
          ("source.now", "state.old", "state.new", "pos", "budget", "which"), recursive=True, label="action")

    def step(n, fallback):
        tag = native_choices.KEYWORDS[n - 1]
        suffix = f"-{n}" if n > 1 else ""
        term = f"known.keyword_statement-found{suffix}.ensures.action model.KeywordStatement-{tag}-con refl"
        return choice_evidence("keyword_statement", fallback, term, occurrence=n)

    last = f"model.KeywordStatement-{native_choices.KEYWORDS[-1]}-con"
    facts = native_choices.ordered(range(1, len(native_choices.KEYWORDS) + 1), step,
                                   f"(known.keyword_statement.ensures.action {last} refl)")
    name = "keyword_statements"
    paths(target, "parser/statement", name, pattern_signature(name).removeprefix("pub(super) "),
          "KeywordCases", "Keywords", "keyword_cases", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, evidence=facts, label="action")


COMPOUND = ("function_def", "if", "class_def", "with", "for", "try", "while")


def compound_guards(target):
    for arm in COMPOUND:
        fn = f"compound_{arm}"
        if arm.endswith("_def"):
            signature = pattern_signature(fn).removeprefix("pub(super) ")
        else:
            signature = f"fn {fn}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/statement", fn, signature, "CompoundGuard", f"check_{arm}", f"{arm}_guard",
              ("-then-not-at",), MEMO_ARGS[:-1], recursive=True)


def branch_ending(name, occurrence):
    suffix = f"-{occurrence}"
    hit = "-3" if name == "for" else "-2" if occurrence == 3 else ""
    arm = "-in-Some" if name == "if" else ""
    facts = "pos, parts" if name == "for" else "pos, same"
    call = f"""(known.borrow-parse_else_block.new, known.parse_else_block-found.result,
            known.parse_else_block-found.ensures.action level, """
    error = f"in_err-found{suffix}"
    return {
        "-" + error: call + f"""inl (known.{error}.field-0, known.{error}.is, refl, known.end-state))""",
        "": call + f"""inr (elim known.match-found{suffix}.branch [
              | inl way ↦ inr (way.in-Some-found{hit}.field-0, grind default_tactic,
                  grind only ({facts}, way.value-is, way.deref{arm}.ensures.value,
                      way.finish_{name}{arm}.ensures.model))
              | inr way ↦ inl (grind default_tactic,
                  grind only ({facts}, way.value-is, way.new.ensures.value, way.deref-in-None.ensures.value,
                      way.finish_{name}-in-None.ensures.model))
            ]))""",
    }


def with_statement(target):
    stores = native_actions.allocations(
        (("items", "clauses.items"), ("body", "clauses.body")),
        native_actions.select("match-flavor", "in-Plain", "in-Async"),
        "known.borrow-with_clauses.new", sources={"clauses": "known.in-Some-found.field-0.value"})
    tail = {k: f"""(λ z same. (known.args.pos, known.in-Some.field-0, known.in-Some-found.field-0.value,
            pos, tag, same, {v}))""" for k, v in stores.items()}
    header = child_call("with_clauses", tail, "known.with_clauses-found.ensures.action level", hit="in-Some-found")
    branches = flavored_paths(header)
    paths(target, "parser/compound", "parse_with_stmt", pattern_signature("parse_with_stmt"),
          "WithStatement", "Parse", "with_model", tuple(k for k in branches if k),
          MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def with_clauses(target):
    header = "fn with_clauses(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<WithClauses>"
    start = """(λ p pos. (known.borrow-with_parenthesised_head.new, known.with_parenthesised_head-found.result,
        known.with_parenthesised_head-found.ensures.action, """
    body = """inr (inr (known.in-Some.field-0, grind default_tactic, λ xs same q end.
        (known.borrow-parse_block.new, known.parse_block-found.result,
         known.parse_block-found.ensures.action level, """
    branches = {
        "-in_err-found": start + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)))",
        "-in_err-found-2": start + body + """inl (known.in_err-found-2.field-0, known.in_err-found-2.is,
            refl, known.end-state))))))""",
        "-in-Some": start + body + """inr (inr (known.in-Some-found.field-0, grind default_tactic,
            λ ys items. grind default_tactic)))))))""",
    }
    block = """inr (grind default_tactic, (known.args.state.new, known.parse_block-found-2.result,
        known.parse_block-found-2.ensures.action level, """
    ends = {
        "-then-block_was_tried": "inl (grind default_tactic)",
        "-in_err-found-4": block + "inl (known.in_err-found-4.field-0, known.in_err-found-4.is, refl, refl)))",
        "-else-found-2": block + "inr (inl (grind default_tactic, grind default_tactic))))",
        "": block + """inr (inr (known.in-Some-found-3.field-0, grind default_tactic,
            λ ys items. grind default_tactic))))""",
    }

    def retry_paths(saved):
        plain = """(known.borrow-with_plain_head.new, known.with_plain_head-found.result,
            grind only (way.state-is, pos, known.with_plain_head-found.ensures.action), """
        paths = {
            "-in_err-found-3": plain + "inl (known.in_err-found-3.field-0, known.in_err-found-3.is, refl, known.end-state))",
            "-else-found": plain + "inr (inl (grind default_tactic, grind default_tactic)))",
        }
        for path, end in ends.items():
            paths[path] = plain + f"""inr (inr (known.in-Some-found-2.field-0, grind default_tactic,
                λ zs values. (known.block_was_tried.result,
                    grind only (way.block_tried-is{saved}, known.block_was_tried.ensures.model), {end}))))"""
        return paths

    second = retry_paths(", end")
    for path, first in retry_paths("").items():
        branches[path] = start + f"""inr (elim known.after-match-found.branch [
            | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, λ xs same q end.
                (way.borrow-parse_block.new, way.parse_block-found.result,
                 way.parse_block-found.ensures.action level, inr (inl (grind default_tactic, {second[path]}))))
            | inr way ↦ inl (grind default_tactic, {first})
        ])))"""
    paths(target, "parser/compound", "with_clauses", header, "WithChoice", "Parse", "with_choice_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def with_retry(target):
    header = "fn block_was_tried(tried: Option<usize>, end: usize) -> bool"
    paths(target, "parser/compound", "block_was_tried", header,
          "WithRetry", "Tried", "tried_model", (), ("tried", "end"))


def with_parentheses(target):
    header = pattern_signature("with_parenthesised_head").removeprefix("pub(super) ").replace("NodeId", "Vec<NodeId>")
    tail = {"-then-not-at-2": "(λ xs same. grind default_tactic)", "": "(λ xs same. grind default_tactic)"}
    child = child_call("with_items", tail, "known.with_items-found.ensures.action")
    branches = {"-then-not-at": "(inr (grind default_tactic))"}
    branches.update({k: f"(inl (grind default_tactic, {v}))" for k, v in child.items()})
    paths(target, "parser/compound", "with_parenthesised_head", header, "WithParen", "Head", "with_paren_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=branches)


def with_items(target):
    header = "fn with_items(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Vec<NodeId>>"
    lib = target / "proofs/Lib.antt"
    imports = """from ml.SeedbedPython.Types use Separated-comma_with_item-con as context_tag
from Rattle.seedbed_python.specs.StatementItems use contexts
"""
    lib.write_text(imports + lib.read_text())
    loop = "known.repeat_separated-sequence.ensures.lines context_tag refl contexts"
    outcomes = {}
    for suffix, tag, branch in (("-in_err-sequence", "Err", "in_err-sequence"), ("", "Ok", "in_ok-sequence")):
        outcomes[suffix] = f"""(known.first_item-start.result, {tag} known.{branch}.field-0,
            known.first_item-start.ensures.model, grind only (known.{branch}.is, {loop}),
            grind default_tactic)"""
    items = child_call("parse_with_item", outcomes, "known.parse_with_item-found.ensures.action")
    paths(target, "parser/compound", "with_items", header, "WithItems", "Items", "with_items_model",
          tuple(k for k in items if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=items)
    tail = {"-then-not-at": "(λ xs same. inr (grind default_tactic))", "": "(λ xs same. inl (grind default_tactic))"}
    plain = child_call("with_items", tail, "known.with_items-found.ensures.action")
    header = pattern_signature("with_plain_head").removeprefix("pub(super) ").replace("NodeId", "Vec<NodeId>")
    paths(target, "parser/compound", "with_plain_head", header, "WithItems", "Plain", "with_plain_model",
          tuple(k for k in plain if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=plain)


def with_item(target):
    header = "fn with_item_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    branches = {"-then-not-at": "(inr (grind default_tactic))"}
    end = {"-then-not-closes": "(grind default_tactic)", "": "(grind default_tactic)"}
    star = "known.parse_star_target-found.ensures.targets ready.0 ready.1"
    for path, case in child_call("parse_star_target", end, star).items():
        branches[path] = f"(inl (grind default_tactic, λ ready. {case}))"
    paths(target, "parser/compound", "with_item_target", header, "WithItem", "Target", "target_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=branches)
    read = """(λ x same. (known.borrow-with_item_target.new, known.with_item_target-found.result,
        known.with_item_target-found.ensures.action, """
    tail = {
        "-in_err-found-2": read + """inl (known.in_err-found-2.field-0, known.in_err-found-2.is,
            refl, known.end-state)))""",
        "-else-found-2": read + """inr (inl (grind default_tactic,
            grind only (pos, same, known.finish.ensures.model)))))""",
        "": read + """inr (inr (known.in-Some-found.field-0, grind default_tactic,
            grind only (pos, same, known.finish-2.ensures.model)))))""",
    }
    expr = "(λ ready. known.parse_expression-found.ensures.expr ready.0 ready.1)"
    calls = child_call("parse_expression", tail, expr)
    branches = native_choices.descending({k: f"(λ p pos. {v})" for k, v in calls.items()})
    paths(target, "parser/compound", "parse_with_item", pattern_signature("parse_with_item"),
          "WithItem", "Item", "with_item_model", tuple(k for k in branches if k), MEMO_ARGS[:-1],
          recursive=True, label="action", evidence=branches)


def flavored_paths(header):
    probe = "(λ p pos. (known.flavor_at-flavor.result, known.flavor_at-flavor.ensures.model, "
    cases = {"-else-flavor_at": probe + "None, known.in-None.is, grind default_tactic))"}
    for suffix, result in header.items():
        cases[suffix] = probe + f"""Some known.in-Some.field-0, known.in-Some.is,
            (known.after_keyword.result, known.after_keyword.ensures.model, λ flavor tag. {result})))"""
    return native_choices.descending(cases)


def for_loop(target):
    file = target / "proofs/Lib.antt"
    file.write_text("from Rattle.seedbed_python.specs.ForLoop use pack_for\n" + file.read_text())
    tail = {k: f"(λ xs items. let parts = pack_for z xs flavor same items tag in {end})"
            for k, end in branch_ending("for", 3).items()}
    body = {}
    for suffix, outcome in hit_outcomes(tail, repeat=True, hit="in-Some-found-2").items():
        if suffix == "-else-found":
            suffix = "-else-found-2"
        body[suffix] = f"""(λ z same. (known.borrow-parse_block.new,
            known.parse_block-found.result, known.parse_block-found.ensures.action level, {outcome}))"""
    header = child_call("for_header", body, "known.for_header-found.ensures.action", hit="in-Some-found")
    branches = flavored_paths(header)
    paths(target, "parser/compound", "parse_for_stmt", pattern_signature("parse_for_stmt"),
          "ForLoop", "Parse", "for_model", tuple(k for k in branches if k),
          MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def compound_flavor(target):
    paths(target, "parser/compound", "flavor_at",
          "fn flavor_at(state: &Parser, pos: usize, keyword: TokenKind) -> Option<Flavor>",
          "FlavorProbe", "At", "flavor_model", ("-then-at", "-then-at-2"), ("state.now", "pos", "keyword"))
    paths(target, "parser/compound", "after_keyword", "fn after_keyword(pos: usize, flavor: Flavor) -> usize",
          "FlavorProbe", "After", "after_keyword_model", (), ("pos", "flavor"),
          evidence="(grind only known.requires) (grind default_tactic)")


def for_header(target):
    header = pattern_signature("for_header").removeprefix("pub(super) ").replace("NodeId", "(NodeId, NodeId)")
    tail = {"-then-not-at": "(λ x same. inr (grind default_tactic))"}
    close = {"-then-not-at-2": "(λ y eq. inr (grind default_tactic))",
             "": "(λ y eq. inl (grind default_tactic))"}
    for suffix, result in hit_outcomes(close, repeat=True).items():
        if suffix == "-else-found":
            suffix = "-else-found-2"
        tail[suffix] = f"""(λ x same. inl (grind default_tactic, (known.borrow-parse_star_expressions.new,
            known.parse_star_expressions-found.result,
            (λ ready. known.parse_star_expressions-found.ensures.stars ready.0 ready.1), {result})))"""
    targets = "(λ ready. known.parse_star_targets-found.ensures.targets ready.0 ready.1)"
    branches = child_call("parse_star_targets", tail, targets)
    paths(target, "parser/compound", "for_header", header, "ForHeader", "Header", "for_header_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=branches)


def conditional_statements(target):
    header = pattern_signature("if_chain").removeprefix("pub(super) ").replace(
        ") -> Step<NodeId>", "    keyword: TokenKind,\n) -> Step<NodeId>")
    child = """(λ head same. (known.borrow-parse_elif_stmt.new, known.parse_elif_stmt-found.result,
        known.parse_elif_stmt-found.ensures.action level n, """
    tail = {
        "-in_err-found-2": child + """inl (known.in_err-found-2.field-0,
            known.in_err-found-2.is, refl, known.end-state)))""",
        "-in-Some": child + """inr (inr (known.in-Some-found.field-0, grind default_tactic,
            (known.singleton_seq-orelse.result, known.singleton_seq-orelse.ensures.model,
             grind only (pos, same, known.deref.ensures.value, known.finish_if.ensures.model))))))""",
    }
    for path, end in branch_ending("if", 3).items():
        tail[path] = child + f"""inr (inl (grind only (known.in_ok-found-2.is, known.in-None-found.is),
            {end}))))"""
    check = "(λ x eq. known.branch-found.ensures.action level x (grind only (tag, eq)))"
    cases = child_call("branch", tail, check)
    branches = {k: f"(λ n k tag p pos. {v})" for k, v in cases.items()}
    paths(target, "parser/compound", "if_chain", header, "IfChain", "Chain", "if_chain_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1] + ("keyword",),
          recursive=True, label="action", domain="lines", evidence=branches)
    cases = depth_evidence("if_chain", "known.if_chain.ensures.action level n")
    for name, result in (("if", "Parse"), ("elif", "Elif")):
        rule = f"parse_{name}_stmt"
        paths(target, "parser/compound", rule, pattern_signature(rule), "IfChain", result, f"{name}_model",
              ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines",
              evidence={k: f"(λ n. {v})" for k, v in cases.items()})


def compound_entry(target):
    supported = {"compound_function_def": "FunctionTest", "compound_if": "IfTest", "compound_class_def": "ClassTest",
                 "compound_with": "WithTest", "compound_for": "ForTest", "compound_try": "TryTest",
                 "compound_while": "LoopTest"}
    for fn, model in supported.items():
        name = fn.removeprefix("compound_")
        if name.endswith("_def"):
            header = pattern_signature(fn).removeprefix("pub(super) ")
            child = name
        else:
            header = f"fn {fn}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
            child = name + "_stmt"
        paths(target, "parser/statement", fn, header, "CompoundEntry", model, f"enter_{name}",
              ("-then-not-at",), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence={
                  "-then-not-at": "(grind default_tactic)",
                  "": f"((λ _. known.parse_{child}.ensures.action level), grind default_tactic)",
              })

    def arm(name, tail):
        return choice_evidence(name, tail, f"known.{name}-found.ensures.action level")

    rules = (*[f"compound_{name}" for name in COMPOUND], "parse_match_stmt")
    last = "known.parse_match_stmt.ensures.action level"
    branches = native_choices.descending(native_choices.ordered(rules, arm, last))
    paths(target, "parser/statement", "parse_compound_stmt", pattern_signature("parse_compound_stmt"),
          "CompoundEntry", "Compound", "enter_compound", tuple(k for k in branches if k),
          MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def while_loop(target):
    tail = {k: f"(λ head same. {v})" for k, v in branch_ending("while", 2).items()}
    cases = child_call("branch", tail, "known.branch-found.ensures.action level")
    branches = native_choices.descending({k: f"(λ p pos. {v})" for k, v in cases.items()})
    paths(target, "parser/compound", "parse_while_stmt", pattern_signature("parse_while_stmt"),
          "WhileLoop", "Parse", "while_model", tuple(k for k in branches if k),
          MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def clause_blocks(target):
    forced = """inl (grind default_tactic, (known.forced-after.result,
        known.forced-after.ensures.model, """
    branches = native_choices.descending({
        "-then-not-at": "inr (grind default_tactic)",
        "-in_err-after": forced + """inl (known.in_err-after.field-0,
        grind default_tactic, grind default_tactic, grind default_tactic)))""",
        "": forced + """inr (known.in_ok-after.field-0, grind default_tactic, grind default_tactic,
        grind default_tactic, known.parse_block.ensures.action level)))""",
    })
    for keyword, result in (("else", "Parse"), ("finally", "Finally")):
        name = f"parse_{keyword}_block"
        signature = pattern_signature(name).replace("NodeId", "Vec<NodeId>")
        paths(target, "parser/compound", name, signature, "ElseBlock", result, f"{keyword}_block_model",
              tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action",
              domain="lines", evidence=branches)


def try_statement(target):
    def group(star, retry):
        child = "repeat_except_star_block" if star else "repeat_except_block"
        number, empty, finish = ("-2", "new-3", "finish_try-2") if star else ("", "new-2", "finish_try-then-end-end")
        handlers = f"in_ok-handlers{number}"
        head = f"""(known.borrow-{child}.new, known.{child}-handlers.result,
            grind only (known.{child}-handlers.ensures.action level, known.{empty}.ensures.value), """
        cases = {"-in_err-handlers" + number: head + f"""inl (known.in_err-handlers{number}.field-0,
            known.in_err-handlers{number}.is, refl, known.end-state))"""}
        start = head + f"inr (known.{handlers}.field-0, known.{handlers}.is, "
        for path, end in retry.items():
            cases[path] = start + f"inr (grind only known.if-end-end{number}.is, {end})))"
        for failed in (False, True):
            tag = "Err" if failed else "Ok"
            branch = f"known.in_{tag.lower()}-tail{number}"
            end = "(refl, known.end-state)" if failed else f"""grind only (pos, items, known.{finish}.ensures.model)"""
            path = "-in_err-tail" + number if failed else "" if star else "-then-end-end"
            cases[path] = start + f"""inl (grind only known.if-end-end{number}.is, (known.borrow-try_tail{number}.new,
            {tag} {branch}.field-0, grind only (known.try_tail-tail{number}.ensures.action level, {branch}.is), {end}))))"""
        return cases

    starred = group(True, {"-then-end-end-2": "(known.no_match-then-end-end.ensures.value, known.end-state)"})
    final = """(λ v items. (known.borrow-parse_finally_block.new, known.parse_finally_block-found.result,
        known.parse_finally_block-found.ensures.action level, """
    body = {
        "-in_err-found-2": final + "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl, known.end-state)))",
        "-in-Some": final + """inr (inr (known.in-Some-found.field-0,
            grind only (known.in_ok-found-2.is, known.in-Some-found.is),
            grind only (pos, items, known.new.ensures.value, known.new-in-Some.ensures.value,
                known.finish_try.ensures.model)))))""",
    }
    for path, chain in group(False, starred).items():
        body[path] = final + f"inr (inl (grind only (known.in_ok-found-2.is, known.in-None-found.is), {chain}))))"
    block = child_call("parse_block", body, "known.parse_block-found.ensures.action level")
    head = """inl (grind only (known.at.ensures.value, known.if-not-at.is),
        (known.forced-after.result, known.forced-after.ensures.model, """
    calls = {"-then-not-at": "inr (grind default_tactic)",
             "-in_err-after": head + "inl (known.in_err-after.field-0, known.in_err-after.is, refl, known.end-state)))"}
    forced = "grind only (known.forced-after.ensures.value, known.in_ok-after.is)"
    for path, rest in block.items():
        rest = rest.replace("known.in-Some.field-0, grind default_tactic",
                            "known.in-Some.field-0, grind only (known.in_ok-found.is, known.in-Some.is)")
        calls[path] = head + f"""inr (known.in_ok-after.field-0, known.in_ok-after.is,
            {forced}, {forced}, {rest})))"""
    branches = native_choices.descending({k: f"(λ p pos. {v})" for k, v in calls.items()})
    paths(target, "parser/compound", "parse_try_stmt", pattern_signature("parse_try_stmt"), "TryStatement",
          "Parse", "try_model", tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True,
          label="action", domain="lines", evidence=branches)


def decorators(target):
    header = "fn decorator(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    tail = {"-then-not-at-2": "(λ x same. inr (grind default_tactic))",
            "": "(λ x same. inl (grind default_tactic, grind default_tactic))"}
    head = child_call("parse_named_expression", tail, "known.parse_named_expression-found.ensures.named")
    branches = {"-then-not-at": "(inr (grind default_tactic))"}
    branches.update({s: f"(inl (grind default_tactic, {c}))" for s, c in head.items()})
    paths(target, "parser/compound", "decorator", header, "Decorators", "Line", "decorator_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=branches)

    signature = pattern_signature("parse_decorators").replace("NodeId", "Vec<NodeId>")
    batch = """known.new.result, known.new.ensures.value, known.repeat_decorator-sequence.result,
        known.repeat_decorator-sequence.ensures.action, """
    result = "inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is, grind default_tactic)"
    exits = {"-in_err-sequence": "inl (known.in_err-sequence.field-0, known.in_err-sequence.is, refl)",
             "-then-end-pos": result, "": result}
    calls = native_choices.descending({k: f"({batch}{term})" for k, term in exits.items()})
    paths(target, "parser/compound", "parse_decorators", signature, "Decorators", "Parse", "decorators_model",
          tuple(k for k in calls if k), MEMO_ARGS[:-1], recursive=True, label="action", evidence=calls)


def gather_loops(target):
    args = ("source.now", "state.old", "budget", "sequence")
    initial = " ".join(f"now.args.{arg}" for arg in args)
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    invariants = target / "proofs/Invariants.antt"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = ("use Rattle.seedbed_python.specs.GatherLoop as gather\n"
           "use Rattle.seedbed_python.specs.Decorators as decor\n"
           "use Rattle.seedbed_python.specs.CaseBlock as caseblocks\n"
           "use Rattle.seedbed_python.specs.HandlerChoice as handlers\n")
    layers = "use Rattle.seedbed_python.specs.Nesting as layers\n"
    inv = use + invariants.read_text()
    if layers not in inv:
        inv = layers + inv
    text = lib.read_text()
    text = link.replace_once(text, needs, use + ("" if layers in text else layers) + needs)
    for child, module, model, entry, domain in (
        ("parse_except_block", "GatherLoop", "Ordinary", "gather.plain (handlers.Input (layers.lines level))", "lines"),
        ("parse_except_star_block", "GatherLoop", "Starred", "gather.star (handlers.StarInput (layers.lines level))", "lines"),
        ("decorator", "Decorators", "Many", "decor.program decor.One", None),
        ("parse_case_block", "CaseBlock", "Many", "caseblocks.program (caseblocks.Input (layers.lines level))", "lines"),
    ):
        file = "pattern" if child == "parse_case_block" else "compound"
        name = "repeat_" + child.removeprefix("parse_")
        binder = "λ level. " if domain else ""
        level = " level" if domain else ""
        index = "(level : ℕ) → " if domain else ""
        signature = f"""fn {name}(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError>"""
        ensure_model(target, f"parser/{file}", signature, module, model, (*args, "state.new"),
                     recursive=True, label="action", domain=domain)
        prefix = f"parser-{file}-{name}"
        anchor = prefix + " = record {\n  loop-found = λ now. Preserves now.args.state.old now.state.old;"
        inv = link.replace_once(inv, anchor, anchor[:-1] + f""" ×
      ({index}gather.Invariant {entry}
          {initial} now.state.old now.sequence);""")
        call = f"""known.loop-found.state
    (record {{ items = known.loop-found.sequence-items; end = known.loop-found.sequence-end }})
    known.borrow-{child}.new known.{child}-found.result (known.loop-found.invariant.1{level})
    (known.{child}-found.ensures.action{level})"""
        stop = f"{binder}gather.exit {entry} {inputs} known.args.state.new _\n    {call}"
        proofs = {
            "loop-found-init": f"(grind default_tactic, {binder}gather.begin {entry} {inputs})",
            "loop-found-preserved": f"""(grind default_tactic, {binder}gather.keep {entry} {inputs}
    {call} known.in-Some.field-0 known.singleton_seq.result known.seq_extend-items.result
    (grind default_tactic) known.if-end-end.is known.singleton_seq.ensures.model
    (grind only (known.seq_extend-items.ensures.model, known.deref.ensures.value)))""",
            "returns-in_err-found-clause-action": f"""{stop}
    (inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
            "returns-clause-action": f"""{stop}
    (inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, inl (way.if-end-end.is, (refl, known.end-state)))
      | inr way ↦ inl (grind default_tactic, (refl, known.end-state))
    ]))""",
        }
        for suffix, proof in proofs.items():
            goal = f"{prefix}-{suffix}"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    invariants.write_text(inv)
    lib.write_text(text)


def handler_choice(target):
    def attempt(child, tail):
        return choice_evidence(child, tail, f"known.{child}-found.ensures.action level")

    for name, result, children in (
        ("parse_except_block", "Plain", ("except_type", "except_named", "except_types", "except_bare")),
        ("parse_except_star_block", "Star", ("except_star_type", "except_star_named", "except_star_types")),
    ):
        last = f"known.{children[-1]}.ensures.action level"
        branches = native_choices.descending(native_choices.ordered(children, attempt, last))
        paths(target, "parser/compound", name, pattern_signature(name), "HandlerChoice", result, name + "_action",
              tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action",
              domain="lines", evidence=branches)


def handler_name(target):
    tail = {
        "-then-not-at": "(λ k same. grind default_tactic)",
        "": """(λ k same. ((λ _. (known.args.pos, known.in-Some.field-0.value, known.node_range-name.result,
            pos, same, known.node_range-name.ensures.model, known.handler_body.ensures.action level)),
            grind default_tactic))""",
    }
    expr = "(λ ready. known.parse_expression-found.ensures.expr ready.0 ready.1)"
    calls = child_call("parse_expression", tail, expr)
    branches = {k: f"(λ p pos. {v})" for k, v in calls.items()}
    handler_variants(target, "named", "HandlerName", branches)


def handler_types(target):
    header = "fn expression_ends_at(state: &Parser, start: usize, end: usize) -> bool"
    paths(target, "parser/compound", "expression_ends_at", header, "HandlerTypes", "Ends", "expression_ends_model",
          (), ("state.now", "start", "end"), witnesses=("memo_get.result", "memo_get.ensures.model"))
    check = """(λ k same. inl (grind default_tactic, known.args.start, at, known.expression_ends_at.result,
            known.expression_ends_at.ensures.model, """
    tail = {
        "-then-not-at": "(λ k same. inr (grind default_tactic))",
        "-then-expression_ends_at": check + "inl (grind default_tactic, grind default_tactic)))",
        "": check + """inr (grind default_tactic, (known.args.pos, Some known.in-Some.field-0.value, None,
                pos, grind only same, refl, known.handler_body.ensures.action level))))""",
    }
    expr = "(λ ready. known.parse_expressions-found.ensures.tuple ready.0 ready.1)"
    calls = child_call("parse_expressions", tail, expr)
    branches = {k: f"(λ p pos start at. {v})" for k, v in calls.items()}
    handler_variants(target, "types", "HandlerTypes", branches)


def handler_variants(target, kind, module, branches):
    clause = kind + "_clause"
    signature = pattern_signature(clause).removeprefix("pub(super) ").replace(
        "    budget: usize,", "    budget: usize,\n    start: usize,")
    paths(target, "parser/compound", clause, signature, module, kind.title() + "Clause", clause + "_model",
          tuple(k for k in branches if k), (*MEMO_ARGS[:-1], "start"), recursive=True, label="action",
          domain="lines", evidence=branches)
    next_clause = f"known.{clause}.ensures.action level p pos"
    for prefix, result, failed, matched in (
        ("except_", kind.title(), "inr (grind default_tactic)", f"inl (grind default_tactic, {next_clause})"),
        ("except_star_", "Star", "grind default_tactic", f"((λ _. {next_clause}), grind default_tactic)"),
    ):
        name = prefix + kind
        header = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/compound", name, header, module, result, name + "_model",
              ("-then-not-at",), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines",
              evidence={"-then-not-at": f"(λ p pos. {failed})", "": f"(λ p pos. {matched})"})


def handler_starts(target):
    bare = "(known.args.pos, None, None, pos, refl, refl, known.handler_body.ensures.action level)"
    for name, result, evidence in (
        ("except_bare", "Bare", bare),
        ("except_star_type", "Star", "known.type_clause.ensures.action level p pos"),
    ):
        signature = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        paths(target, "parser/compound", name, signature, "HandlerStart", result, name + "_model",
              ("-then-not-at",), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence={
                  "-then-not-at": "(λ p pos. grind default_tactic)",
                  "": f"(λ p pos. ((λ _. {evidence}), grind default_tactic))",
              })


def handler_body(target):
    stores = native_actions.allocations((("body_list", "body.value"),), initial="known.borrow-parse_block.new",
                                        sources={"body": "known.in-Some.field-0"})
    save = {k: f"""(λ ys items. (known.args.pos, known.args.parts.0, known.args.parts.1,
        known.in-Some.field-0.value, pos, ty, id, items, {v}))""" for k, v in stores.items()}
    block = child_call("parse_block", save, "known.parse_block-found.ensures.action level")
    body = {k: f"(λ p pos kind name ty id. {v})" for k, v in block.items()}
    clause = pattern_signature("type_clause").removeprefix("pub(super) ").replace(
        "    budget: usize,", "    budget: usize,\n    start: usize,")
    signature = clause.replace("fn type_clause(", "fn handler_body(").replace(
        "    start: usize,", "    parts: (Option<NodeId>, Option<TextRange>, usize),")
    paths(target, "parser/compound", "handler_body", signature, "HandlerBody", "Body", "handler_body_model",
          tuple(k for k in body if k), (*MEMO_ARGS[:-1], "parts"), recursive=True, label="action",
          domain="lines", evidence=body)
    tail = {
        "-then-not-at": "(λ k same. inr (grind default_tactic))",
        "": """(λ k same. inl (grind default_tactic, (known.args.pos, Some known.in-Some.field-0.value, None,
            pos, grind only same, refl, known.handler_body.ensures.action level)))""",
    }
    expr = "(λ ready. known.parse_expression-found.ensures.expr ready.0 ready.1)"
    calls = child_call("parse_expression", tail, expr)
    branches = {k: f"(λ p pos. {v})" for k, v in calls.items()}
    paths(target, "parser/compound", "type_clause", clause, "HandlerBody", "TypeClause", "type_clause_model",
          tuple(k for k in branches if k), (*MEMO_ARGS[:-1], "start"), recursive=True, label="action",
          domain="lines", evidence=branches)
    signature = "fn except_type(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    paths(target, "parser/compound", "except_type", signature, "HandlerBody", "Typed", "except_type_model",
          ("-then-not-at",), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence={
              "-then-not-at": "(λ p pos. inr (grind default_tactic))",
              "": "(λ p pos. inl (grind default_tactic, known.type_clause.ensures.action level p pos))",
          })


def try_tail(target):
    final = {
        "-in_err-found-2": "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl)",
        "": """inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
            elim known.match-found-2.branch [
              | inl way ↦ grind default_tactic
              | inr way ↦ grind default_tactic
            ])""",
    }
    split = "elim known.match-found.branch [ | inl way ↦ grind default_tactic | inr way ↦ grind default_tactic ]"
    cases = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    for path, end in final.items():
        cases[path] = f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            (known.match-found.value-field-0, known.match-found.value-field-1, {split}, {split},
             known.parse_finally_block-found.result, known.parse_finally_block-found.ensures.action level, {end}))"""
    calls = {k: f"""(known.borrow-parse_else_block.new, known.parse_else_block-found.result,
        known.parse_else_block-found.ensures.action level, {v})""" for k, v in cases.items()}
    signature = """fn try_tail(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    pos: usize,
) -> Result<TryTail, ParseError>"""
    paths(target, "parser/compound", "try_tail", signature, "TryTail", "Read", "try_tail_model",
          tuple(k for k in calls if k), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=calls)


def branch_header(target):
    signature = pattern_signature("branch").removeprefix("pub(super) ").replace(
        ") -> Step<NodeId>", "    keyword: TokenKind,\n) -> Step<Branch>")
    tail = {"-then-not-at-2": "(λ test same. inr (grind default_tactic))"}
    for suffix, term in hit_outcomes("(λ body built. grind default_tactic)", repeat=True).items():
        if suffix == "-else-found":
            suffix = "-else-found-2"
        tail[suffix] = f"""(λ test same. inl (grind default_tactic, (known.args.state.new,
            known.parse_block-found.result, known.parse_block-found.ensures.action level, {term})))"""
    head = child_call("parse_named_expression", tail, "known.parse_named_expression-found.ensures.named")
    branches = {"-then-not-at": "(λ k tag. inr (grind default_tactic))"}
    branches.update({s: f"(λ k tag. inl (grind default_tactic, {c}))" for s, c in head.items()})
    paths(target, "parser/compound", "branch", signature, "Branch", "Check", "branch_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1] + ("keyword",),
          recursive=True, label="action", domain="lines", evidence=branches)


def blocks(target):
    indented = pattern_signature("block_indented").removeprefix("pub(super) ").replace("NodeId", "Vec<NodeId>")
    finish = {"-then-not-at-2": "inr (grind default_tactic)", "": "inl (grind default_tactic)"}
    child = child_call("parse_statements", finish, "known.parse_statements-found.ensures.action level")
    cases = {"-then-not-at": "(grind default_tactic)"}
    cases.update({k: f"((λ _. {v}), grind default_tactic)" for k, v in child.items()})
    paths(target, "parser/compound", "block_indented", indented, "Blocks", "Indented", "indented_model",
          tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=cases)
    signature = pattern_signature("parse_block").replace("NodeId", "Vec<NodeId>")
    choices = choice_evidence("block_indented", "known.parse_simple_stmts.ensures.action",
                              "known.block_indented-found.ensures.action level")
    branches = native_choices.descending(choices)
    paths(target, "parser/compound", "parse_block", signature, "Blocks", "Block", "block_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, label="action", domain="lines", evidence=branches)


def compound_order(target):
    arms = tuple(f"compound_{arm}" for arm in COMPOUND)
    source = (target / "src/parser/statement.rt").read_text()
    name = "parse_compound_stmt"
    native_choices.check_body(port_runtime.erase("parser/statement", source), name, (*arms, "parse_match_stmt"))
    evidence = native_choices.compound_evidence(arms)
    paths(target, "parser/statement", name, pattern_signature(name), "CompoundOrder", "Checked", "compound_model",
          tuple(key for key in evidence if key), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def statement_entry(target):
    name = "type_alias_statement"
    header = pattern_signature(name).removeprefix("pub(super) ")
    paths(target, "parser/statement", name, header, "StatementEntry", "Soft", "type_statement_model",
          ("-then-not-at_soft_keyword",), MEMO_ARGS[:-1], recursive=True, label="action", evidence={
              "-then-not-at_soft_keyword": f"{TYPE_TEST} (grind default_tactic)",
              "": f"{TYPE_TEST} ((λ _. known.parse_type_alias.ensures.alias), grind default_tactic)",
          })
    labels = {"parse_assignment": "assignment n", "type_alias_statement": "action", "expression_statement": "value_node n"}
    order = native_choices.ordered((*labels, "keyword_statements"), lambda child, tail: choice_evidence(
        child, tail, f"known.{child}-found.ensures.{labels[child]}"), "known.keyword_statements-2.ensures.action")
    seen = "grind only known.if-cannot_start_expression.is"
    cases = {"-then-cannot_start_expression": f"(inl ({seen}, known.keyword_statements.ensures.action))"}
    cases.update({path: f"(inr ({seen}, λ n. {proof}))" for path, proof in order.items()})
    paths(target, "parser/statement", "simple_stmt_raw", pattern_signature("simple_stmt_raw"),
          "StatementEntry", "Raw", "statement_shortcut", tuple(key for key in cases if key), MEMO_ARGS[:-1],
          recursive=True, label="action", evidence=cases,
          witnesses=("cannot_start_expression.result", "cannot_start_expression.ensures.model"))
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::SimpleStmt") != 1:
        raise ValueError("unexpected simple statement dispatch")
    child = dispatch_proof(arms, "SimpleStmt", "simple_stmt_raw", "action")
    paths(target, "parser", "memo_dispatch", header, "StatementEntry", "Dispatch", "dispatch_statement",
          (), MEMO_ARGS, recursive=True, label="action", evidence=f"({child})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "StatementEntry", "Lookup", "lookup_statement",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="action", evidence=memo_evidence("action"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    evidence = bypass_evidence("known.simple_stmt_raw.ensures.action", "known.memoized.ensures.action",
                               "-then-budget-gt32")
    paths(target, "parser/statement", "parse_simple_stmt", pattern_signature("parse_simple_stmt"),
          "StatementEntry", "Statement", "statement_model_entry", tuple(key for key in evidence if key), MEMO_ARGS[:-1],
          recursive=True, label="action", evidence=evidence)


def simple_gathered(target):
    finish = {"-in_err-sequence": "(inl (known.in_err-sequence.field-0, grind default_tactic, grind default_tactic))"}
    seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
    for suffix, case in (("-then-not-at", f"inr ({seen}, (known.no_match.ensures.value, refl))"),
                         ("", f"inl ({seen}, known.matched.ensures.value)")):
        finish[suffix] = f"""(inr (known.in_ok-sequence.field-0, grind default_tactic,
            (known.optional-end.result, known.optional-end.ensures.model, {case})))"""
    signature = """fn simple_stmts_gathered(
    source: &[u8],
    state: &mut Parser,
    first: &Hit<NodeId>,
    budget: usize,
) -> Step<Vec<NodeId>>"""
    paths(target, "parser/statement", "simple_stmts_gathered", signature, "StatementItems", "Group",
          "statement_group", tuple(key for key in finish if key),
          ("source.now", "state.old", "state.new", "first.now", "budget"), recursive=True, label="action",
          witnesses=("first_item.result", "repeat_separated-sequence.result", "borrow-repeat_separated.new",
                     "first_item.ensures.model", "repeat_separated-sequence.ensures.lines"),
          evidence={key: f"{term} known.end-state" for key, term in finish.items()})


def simple_batch(target):
    seen = "grind only (known.at.ensures.value, {}.is)"
    group = "known.simple_stmts_gathered"
    cases = {
        "-in_err-parse_simple_stmt": "inl (known.in_err-parse_simple_stmt.field-0, "
                                     "known.in_err-parse_simple_stmt.is, refl, known.end-state)",
        "-else-parse_simple_stmt": "inr (inl (grind default_tactic, (known.end-state, known.no_match.ensures.value)))",
        "-then-at": f"""inr (inr (known.in-Some.field-0, grind default_tactic,
            inl ({seen.format('known.if-at')}, known.end-state, known.matched.ensures.value)))""",
    }
    tails = hit_outcomes("known.matched-2.ensures.value", hit="in-Some-simple_stmts_gathered")
    for suffix, term in tails.items():
        suffix = suffix.replace("-found", "-simple_stmts_gathered")
        term = term.replace("-found.", "-simple_stmts_gathered.")
        cases[suffix] = f"""inr (inr (known.in-Some.field-0, grind default_tactic,
            inr ({seen.format('known.if-at')}, {group}.result, {group}.ensures.action, {term})))"""
    branches = native_choices.descending({
        key: f"(known.borrow-parse_simple_stmt.new, known.parse_simple_stmt.result, "
             f"known.parse_simple_stmt.ensures.action, {term})" for key, term in cases.items()})
    signature = "fn simple_batch(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Statements>"
    paths(target, "parser/statement", "simple_batch", signature, "BatchEntry", "Simple", "simple_action",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, evidence=branches, label="action")


def statement_lists(target):
    signature = "fn statement_list(found: Step<Statements>) -> Step<Vec<NodeId>>"
    paths(target, "parser/statement", "statement_list", signature, "StatementList", "Convert", "statement_list_model",
          ("-in_err-found", "-else-found"), ("found",))
    signature = pattern_signature("parse_statement").replace("NodeId", "Vec<NodeId>")
    paths(target, "parser/statement", "parse_statement", signature, "BatchEntry", "NodeListFor",
          "nodes_under", (), MEMO_ARGS[:-1], recursive=True, label="action", domain="compound",
          evidence="known.statement_batch.result (known.statement_batch.ensures.action level) "
                   "known.statement_list.ensures.model")
    signature = pattern_signature("parse_simple_stmts").replace("NodeId", "Vec<NodeId>")
    paths(target, "parser/statement", "parse_simple_stmts", signature, "BatchEntry", "SimpleList",
          "simple_nodes", (), MEMO_ARGS[:-1], recursive=True, label="action",
          witnesses=("simple_batch.result", "simple_batch.ensures.action"),
          evidence="known.statement_list.ensures.model")


def statement_batch(target):
    signature = pattern_signature("statement_batch").removeprefix("pub(super) ").replace("NodeId", "Statements")
    name = "parse_compound_stmt"
    contract = f"""layers.select known.args.source.now known.args.state.old known.borrow-{name}.new
          known.args.pos known.in_ok-budget.field-0 known.{name}-found.result
          known.{name}-found.ensures.model known.{name}-found.ensures.action level"""
    cases = {
        "-in_err-found": "inl (known.in_err-found.field-0, grind default_tactic, refl, known.end-state)",
        "-in-Some": "inr (inr (known.in-Some.field-0, grind default_tactic, "
                    "(known.end-state, known.matched.ensures.value)))",
        "": "inr (inl (grind only (known.in_ok-found.is, known.in-None.is), known.simple_batch.ensures.action))",
    }
    branches = native_choices.descending({
        key: f"(known.borrow-{name}.new, known.{name}-found.result, {contract}, {term})" for key, term in cases.items()})
    paths(target, "parser/statement", "statement_batch", signature, "BatchEntry", "Under", "statement_under",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, evidence=branches,
          label="action", domain="compound")


def lookahead_rules(target):
    for module, name, item, model, proof, branches in (
        ("definition", "parse_func_type_comment", "NodeId", "Comment", "comment_model", ()),
        ("target", "parse_t_lookahead", "()", "Look", "look_model", ("-then-at",)),
    ):
        signature = f"""pub(super) fn {name}(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<{item}>"""
        paths(target, f"parser/{module}", name, signature, "LookaheadRules", model, proof,
              ("-in_err-descend", *branches), ("state.old", "state.new", "pos", "budget"))


def optional_matches(target):
    pair = ("state.old", "state.new", "pos", "budget")
    for file, name, child, result, model, proof, args, recursive in (
        ("target", "followed_by_lookahead", "parse_t_lookahead", "bool", "Follow", "follow_model", pair, False),
        ("lambda", "optional_kwds", "parse_lambda_kwds", "(Option<NodeId>, usize)", "Keywords",
         "optional_kwds_model", ("source.now", *pair), True),
    ):
        signature = pattern_signature(name).removeprefix("pub(super) ")
        signature = signature.replace("Step<NodeId>", f"Result<{result}, ParseError>")
        paths(target, f"parser/{file}", name, signature, "OptionalMatch", model, proof, ("-in_err-found",),
              args, recursive=recursive, witnesses=(f"{child}-found.result", f"{child}-found.ensures.model"))


EXPRESSION_LEVEL = ("ExpressionEntry", "roll")


def dict_pairs(target):
    finish = "(λ v value. (grind default_tactic, refl))"
    tail = {"-then-not-at": "(λ k key. inr (grind default_tactic))"}
    for suffix, term in hit_outcomes(finish, repeat=True).items():
        if suffix == "-else-found":
            suffix += "-2"
        tail[suffix] = f"""(λ k key. inl (grind default_tactic, (known.args.state.new,
            known.parse_expression-found-2.result, known.parse_expression-found-2.ensures.expr level, {term})))"""
    entry = native_choices.descending(child_call("parse_expression", tail, "known.parse_expression-found.ensures.expr level"))
    unpack = {"-then-not-at": "inr (grind default_tactic)"}
    for path, outcome in hit_outcomes(finish).items():
        unpack[path] = f"""inl (grind default_tactic, (known.args.state.new, known.parse_bitwise_or-found.result,
            (λ available. elim available [
              | inl cached ↦ known.parse_bitwise_or-found.ensures.lookup cached
              | inr fresh ↦ known.parse_bitwise_or-found.ensures.operand fresh.0 fresh.1
            ]), {outcome}))"""
    item = native_choices.descending(choice_evidence("unpacked_pair", "known.parse_kvpair.ensures.model level"))
    comma = {"-then-not-at": "inr (grind default_tactic)",
             "": "inl (grind default_tactic, known.parse_double_starred_kvpair.ensures.model level)"}
    for name, result, proof, facts in (
        ("parse_kvpair", "Entry", "kvpair_model", entry),
        ("unpacked_pair", "Unpacked", "unpacked_model", unpack),
        ("parse_double_starred_kvpair", "Item", "dict_item_model", item),
        ("comma_pair", "Comma", "comma_pair_model", comma),
    ):
        header = pattern_signature(name).replace("Step<NodeId>", "Step<(Option<NodeId>, NodeId)>")
        if not name.startswith("parse_"):
            header = header.removeprefix("pub(super) ")
        paths(target, "parser/display", name, header, "DictPair", result, proof, tuple(k for k in facts if k),
              MEMO_ARGS[:-1], recursive=True, evidence={k: f"({v})" for k, v in facts.items()},
              domain=None if name == "unpacked_pair" else EXPRESSION_LEVEL)


def dict_gather(target):
    header = """fn repeat_pairs(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError>"""
    args = ("source.now", "state.old", "budget", "sequence")
    module = "Rattle.seedbed_python.specs.DictGather"
    inv = target / "proofs/Invariants.antt"
    old = """parser-display-repeat_pairs = record {
  loop-found = λ now. Preserves now.args.state.old now.state.old;"""
    initial = " ".join(f"now.args.{arg}" for arg in args)
    layers = "use Rattle.seedbed_python.specs.ExpressionEntry as expressionentry\n"
    new = old[:-1] + f" ×\n      ((level : ℕ) → TrackDict (expressionentry.roll level) {initial} now.state.old now.sequence);"
    inv.write_text(layers + f"from {module} use Track as TrackDict\n" + link.replace_once(inv.read_text(), old, new))
    call = """known.loop-found.state
    (record { keys = known.loop-found.sequence-keys; values = known.loop-found.sequence-values;
              end = known.loop-found.sequence-end }) known.borrow-comma_pair.new known.comma_pair-found.result
    (known.loop-found.invariant.1 level) (known.comma_pair-found.ensures.model level)"""
    paths(target, "parser/display", "repeat_pairs", header, "DictGather", "Repeat", "end_dict_pairs",
          ("-in_err-found",), (*args, "state.new"), recursive=True, domain=EXPRESSION_LEVEL, evidence={
              "-in_err-found": f"""{call}
    (inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
              "": f"""{call}
    (inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, inl (way.if-end-end.is, (refl, known.end-state)))
      | inr way ↦ inl (grind default_tactic)
    ]))""",
          })
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_dict_pairs, keep_dict_pair\n{needs}")
    inputs = "(expressionentry.roll level) " + " ".join(f"known.args.{arg}" for arg in args)
    proofs = {
        "init": f"(grind default_tactic, λ level. begin_dict_pairs {inputs})",
        "preserved": f"""(grind only (known.loop-found.invariant.0, known.comma_pair-found.ensures.frame),
    λ level. keep_dict_pair {inputs} {call}
    known.in-Some.field-0 (record {{ keys = known.borrow-push.new;
        values = known.borrow-push-then-end-end.new; end = known.in-Some.field-0.end }})
    (grind only (known.in_ok-found.is, known.in-Some.is)) known.if-end-end.is
    (known.push.ensures.value, known.push-then-end-end.ensures.value, refl,
     grind only (known.ranges-loop-found.sequence-keys-facts.0, known.wide_words.address_space),
     grind only (known.ranges-loop-found.sequence-values-facts.0, known.wide_words.address_space)))""",
    }
    for ending, proof in proofs.items():
        goal = f"parser-display-repeat_pairs-loop-found-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
    name = "parse_double_starred_kvpairs"
    header = pattern_signature(name).replace("Step<NodeId>", "Step<(Vec<Option<NodeId>>, Vec<NodeId>)>")
    finish = {}
    for branch in ("-in_err-sequence", ""):
        result = "Err known.in_err-sequence.field-0" if branch else "Ok known.in_ok-sequence.field-0"
        status = "err" if branch else "ok"
        end = ("(refl, refl)" if branch else
               "(known.optional-end.result, grind only (known.end-state, known.optional-end.ensures.model), known.matched.ensures.value)")
        finish[branch] = f"""(λ x eq. (known.singleton_optional.result, known.singleton_seq.result,
            {result}, grind only (eq, known.singleton_optional.ensures.model),
            grind only (eq, known.singleton_seq.ensures.model),
            grind only (known.end-state, known.in_{status}-sequence.is, known.repeat_pairs-sequence.ensures.model level), {end}))"""
    calls = child_call("parse_double_starred_kvpair", finish, "known.parse_double_starred_kvpair-found.ensures.model level")
    paths(target, "parser/display", name, header, "DictGather", "Gathered", "dict_gather_model",
          tuple(k for k in calls if k) + ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True,
          evidence=native_choices.descending(calls), domain=EXPRESSION_LEVEL)


def dict_display(target):
    tails = {"-then-not-at-2": "inr (grind default_tactic)"}
    for path in ("-in_err-keys", "-in_err-values", ""):
        tail = "known.finish.ensures.model"
        for field, add, deref in (("values", "add_list", "deref-2"), ("keys", "add_optional_list", "deref")):
            if field == "values" and path == "-in_err-keys":
                continue
            failed = path == f"-in_err-{field}"
            status, tag = ("in_err", "Err") if failed else ("in_ok", "Ok")
            branch = f"known.{status}-{field}"
            rest = "(refl, known.end-state)" if failed else tail
            tail = f"""(known.borrow-{add}.new, {tag} {branch}.field-0,
              grind only (known.{deref}.ensures.value, {branch}.is, known.{add}-{field}.ensures.model), {rest})"""
        tails[path] = f"inl (grind default_tactic, {tail})"
    calls = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    for path, tail in tails.items():
        calls[path] = f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            ((known.match-found.value-field-0, known.match-found.value-field-1, known.match-found.value-field-2),
              elim known.match-found.branch [
                | inl way ↦ grind default_tactic
                | inr way ↦ grind default_tactic
              ], {tail}))"""
    child = "parse_double_starred_kvpairs"
    facts = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for path, term in calls.items():
        facts[path] = f"""(λ ready. inl (grind default_tactic, (known.borrow-{child}.new, known.{child}-found.result,
          known.{child}-found.ensures.model level (ready (grind default_tactic)), {term})))"""
    proof = native_choices.descending(facts)
    paths(target, "parser/expression", "parse_dict", pattern_signature("parse_dict"), "DictDisplay", "Dict",
          "dictionary_model", tuple(k for k in proof if k), MEMO_ARGS[:-1], recursive=True, label="display",
          evidence=proof, domain=EXPRESSION_LEVEL)


def slice_bounds(target):
    header = pattern_signature("optional_expression").removeprefix("pub(super) ")
    header = header.replace("Step<NodeId>", "Result<(Option<NodeId>, usize), ParseError>")
    paths(target, "parser/display", "optional_expression", header, "SliceBounds", "Bound", "bound_model",
          ("-in_err-found",), MEMO_ARGS[:-1], recursive=True, label="bound",
          witnesses=("parse_expression-found.result", "parse_expression-found.ensures.expr"))
    stride = {"-then-not-at": "inr (grind default_tactic)",
              "": "inl (grind default_tactic, known.optional_expression.ensures.bound)"}
    paths(target, "parser/display", "slice_step", header.replace("optional_expression", "slice_step"),
          "SliceBounds", "Stride", "stride_model", ("-then-not-at",), MEMO_ARGS[:-1],
          recursive=True, evidence={key: f"({term})" for key, term in stride.items()}, label="bound")

    def read(name, tails):
        child = "slice_step" if name == "step" else "optional_expression"
        suffix = "-2" if name == "upper" else ""
        start = f"""(known.borrow-{child}{suffix}.new, known.{child}-{name}.result,
            known.{child}-{name}.ensures.bound n, """
        error = f"inl (known.in_err-{name}.field-0, known.in_err-{name}.is, grind default_tactic, grind default_tactic))"
        ok = f"inr (known.in_ok-{name}.field-0, known.in_ok-{name}.is, "
        return {f"-in_err-{name}": start + error} | {k: start + ok + v + "))" for k, v in tails.items()}

    step = read("step", {"": "known.finish.ensures.model"})
    upper = {key: f"inl (grind default_tactic, {term})" for key, term in read("upper", step).items()}
    lower = read("lower", {"-then-not-at": "inr (grind default_tactic)", **upper})
    paths(target, "parser/display", "slice_range", native_atoms.signature("slice_range"), "SliceBounds",
          "Range", "slice_range_model", tuple(k for k in lower if k), MEMO_ARGS[:-1], recursive=True,
          evidence={key: f"(λ n. {term})" for key, term in lower.items()}, label="bound")


def slice_choices(target):
    choice = choice_evidence("slice_range", "known.parse_named_expression.ensures.named",
                             "known.slice_range-found.ensures.bound n")
    single = child_call("parse_slice", dict.fromkeys(("-then-at", ""), "(grind default_tactic)"),
                        "(known.parse_slice-found.ensures.slice n ready)")
    item = choice_evidence("parse_slice", "(known.parse_starred_expression.ensures.slice n)",
                           "known.parse_slice-found.ensures.slice n")
    star = native_nodes.evidence("parse_starred_expression", {}, child_call, choice_evidence, proof="expr n")
    for module, name, result, proof, facts in (
        ("display", "parse_slice", "Slice", "slice_rule_model", native_choices.descending(choice)),
        ("expression", "single_slice", "Single", "single_slice_model",
         {key: f"(λ ready. {term})" for key, term in single.items()}),
        ("argument", "parse_starred_expression", "Starred", "starred_slice_model", star),
        ("expression", "slice_or_starred", "Alternative", "slice_item_model", item),
    ):
        header = native_atoms.signature(name) if name == "single_slice" else pattern_signature(name)
        paths(target, f"parser/{module}", name, header, "SliceChoice", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True,
              evidence={key: f"(λ n. {term})" for key, term in facts.items()}, label="slice")


def tuple_items(multi, repeat="repeat_separated", label="items"):
    cases = {}
    for branch in ("-in_err-sequence", "-then-end-after_first", "-in_err-elts", ""):
        result, status = "Ok known.in_ok-sequence.field-0", "ok"
        if branch == "-in_err-sequence":
            result, status = "Err known.in_err-sequence.field-0", "err"
            post = "(refl, known.end-state)"
        elif branch == "-then-end-after_first":
            if not multi:
                continue
            post = "inl (known.if-end-after_first.is, (grind default_tactic))"
        else:
            entered = "err" if branch else "ok"
            ids = "Err known.in_err-elts.field-0" if branch else "Ok known.in_ok-elts.field-0"
            finish = "(refl, known.end-state)" if branch else "known.finish.ensures.model"
            post = f"""(known.optional-end.result, known.optional-end.ensures.model, (known.borrow-add_list.new, {ids},
                grind only (known.deref.ensures.value, known.in_{entered}-elts.is, known.add_list-elts.ensures.model),
                {finish}))"""
            if multi:
                post = f"inr (grind only known.if-end-after_first.is, {post})"
        cases[branch] = f"""(known.first_item.result, known.borrow-{repeat}.new, {result},
            known.first_item.ensures.model,
            grind only (known.in_{status}-sequence.is, known.{repeat}-sequence.ensures.{label}), {post})"""
    return cases


def tuples(target):
    indices = child_call("slice_or_starred", tuple_items(False), "known.slice_or_starred-found.ensures.slice n")
    values = child_call("parse_expression", tuple_items(True), "known.parse_expression-found.ensures.expr n")
    choice = choice_evidence("single_slice", "(known.slices_tuple.ensures.tuple n)",
                             "known.single_slice-found.ensures.slice n")
    for name, result, proof, facts in (
        ("slices_tuple", "Tuples", "slices_tuple_model", indices),
        ("expressions_tuple", "Expressions", "expressions_tuple_model", values),
        ("parse_slices", "Slices", "all_slices_model", native_choices.descending(choice)),
    ):
        header = pattern_signature(name) if name.startswith("parse_") else native_atoms.signature(name)
        paths(target, "parser/expression", name, header, "Tuples", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True,
              evidence={key: f"(λ n. {term})" for key, term in facts.items()}, label="tuple")


def star_lists(target):
    tail = {k: f"inl (grind default_tactic, {v})" for k, v in tuple_items(False).items()}
    tail["-then-not-at"] = "inr (grind default_tactic)"
    child = "parse_star_expression"
    cases = child_call(child, tail, f"known.{child}.ensures.star")
    body = {k.replace("found", child): v.replace(f"{child}-found", child).replace("in_err-found", f"in_err-{child}")
            for k, v in cases.items()}
    name = "star_expressions_body"
    paths(target, "parser/expression", name, pattern_signature(name).removeprefix("pub(super) "),
          "StarList", "Body", "star_list_body", tuple(k for k in body if k), MEMO_ARGS[:-1],
          recursive=True, label="stars", evidence=body)
    entry = "parse_star_expressions"
    paths(target, "parser/expression", entry, pattern_signature(entry), "StarList", "Expressions", "star_list_entry",
          ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="stars",
          evidence=expression_depth(depth_evidence(name, "known.star_expressions_body.ensures.stars f")))


def optional_nodes(target):
    tails = {
        "-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)",
        "": """inr (known.in_ok-found.field-0, known.in_ok-found.is,
            ((known.match-found.value-field-0, known.match-found.value-field-1),
             elim known.match-found.branch [
               | inl way ↦ grind only (way.in-Some.is, way.value-field-0-is, way.value-field-1-is)
               | inr way ↦ grind only (way.in-None.is, way.value-field-0-is, way.value-field-1-is)
             ], known.finish.ensures.model))""",
    }
    arms = {"-then-not-at": "λ _. inr (grind default_tactic)"}
    for path, tail in tails.items():
        arms[path] = f"""λ ready. inl (grind default_tactic,
            (known.borrow-parse_star_expressions.new, known.parse_star_expressions-found.result,
             known.parse_star_expressions-found.ensures.stars f (ready (grind default_tactic)), {tail}))"""
    plain = native_nodes.evidence("expression_statement", {}, child_call, choice_evidence, proof="stars f")
    for module, name, result, proof, facts in (
        ("expression", "yield_value", "Yield", "yield_value_model", arms),
        ("statement", "parse_return_stmt", "Return", "return_stmt_model", native_choices.descending(arms)),
        ("statement", "expression_statement", "Plain", "expression_stmt_model", plain),
    ):
        header = pattern_signature(name)
        if name == "yield_value":
            header = "fn yield_value(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        if name == "expression_statement":
            header = header.removeprefix("pub(super) ")
        paths(target, f"parser/{module}", name, header, "OptionalNode", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, label="value_node",
              evidence=expression_depth(facts))


def yield_expressions(target):
    source = {"-then-not-at": "(λ _. grind default_tactic)"}
    child = "(known.parse_expression-found.ensures.expr f (ready starts))"
    for path, proof in child_call("parse_expression", "known.finish.ensures.model", child).items():
        source[path] = f"(λ ready. ((λ starts. {proof}), grind default_tactic))"
    expr = choice_evidence("yield_from", "(known.yield_value.ensures.value_node f)",
                           "known.yield_from-found.ensures.emission f")
    stmt = native_nodes.evidence("parse_yield_stmt", {}, child_call, choice_evidence, proof="emission f")
    first = "known.parse_yield_expr-found.ensures.emission f"
    rhs = choice_evidence("parse_yield_expr", "(known.parse_star_expressions.ensures.stars f)", first)
    group = choice_evidence("parse_yield_expr", "known.parse_named_expression.ensures.named", first)
    for module, name, result, proof, facts in (
        ("expression", "yield_from", "From", "yield_from_model", source),
        ("expression", "parse_yield_expr", "Expression", "yield_expr_model", native_choices.descending(expr)),
        ("statement", "parse_yield_stmt", "Statement", "yield_stmt_model", stmt),
        ("statement", "parse_annotated_rhs", "Annotated", "annotated_rhs_model", native_choices.descending(rhs)),
        ("expression", "group_inner", "Inner", "group_inner_model", group),
    ):
        header = pattern_signature(name) if name.startswith("parse_") else native_atoms.signature(name)
        paths(target, f"parser/{module}", name, header, "YieldExpr", result, proof, tuple(k for k in facts if k),
              MEMO_ARGS[:-1], recursive=True, label="emission", evidence=expression_depth(facts))


def statement_suffixes(target):
    def pair(child):
        tails = {
            "-in_err-found-2": "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl, known.end-state)",
            "": """inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
                (known.match-found-2.value-field-0, known.match-found-2.value-field-1),
                elim known.match-found-2.branch [
                  | inl way ↦ grind default_tactic
                  | inr way ↦ grind default_tactic
                ], known.finish.ensures.model)""",
        }
        finish = {key: f"""(known.borrow-{child}.new, known.{child}-found.result,
            known.{child}-found.ensures.edge, {term})""" for key, term in tails.items()}
        first = "(λ ready. known.parse_expression-found.ensures.expr ready.0 ready.1)"
        call = child_call("parse_expression", finish, first)
        return {"-then-not-at": "(inr (grind default_tactic))"} | {
            key: f"(inl (grind default_tactic, {term}))" for key, term in call.items()}

    def retry(tail):
        return choice_evidence("raise_with_exception", tail, "known.raise_with_exception-found.ensures.suffix")

    cases = retry("inl (grind default_tactic, known.finish.ensures.model)")
    cases["-then-not-at"] = retry("inr (grind default_tactic)")[""]
    for name, result, proof, facts in (
        ("raise_with_exception", "Exception", "raise_with_model", pair("raise_cause")),
        ("parse_raise_stmt", "Raise", "raise_stmt_model", native_choices.descending(cases)),
        ("parse_assert_stmt", "Assert", "assert_stmt_model", native_choices.descending(pair("assert_message"))),
    ):
        header = pattern_signature(name)
        if name == "raise_with_exception":
            header = header.removeprefix("pub(super) ")
        paths(target, "parser/statement", name, header, "StatementSuffix", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, label="suffix", evidence=facts)


def expression_lists(target):
    tail = {"-then-not-at": "inr (grind default_tactic)"}
    for path, variant, ids, finish in (
        ("-in_err-elts", "err", "Err known.in_err-elts.field-0", "(refl, known.end-state)"),
        ("", "ok", "Ok known.in_ok-elts.field-0", "known.finish.ensures.model"),
    ):
        tail[path] = f"""inl (grind default_tactic,
            (known.singleton_seq.result, known.singleton_seq.ensures.model, (known.borrow-add_list.new, {ids},
             grind only (known.deref.ensures.value, known.in_{variant}-elts.is, known.add_list-elts.ensures.model),
             {finish})))"""
    single = child_call("parse_expression", tail, "(known.parse_expression-found.ensures.expr n ready)")
    paths(target, "parser/expression", "expressions_single", pattern_signature("expressions_single").removeprefix("pub(super) "),
          "ExpressionList", "Single", "single_expression_model", tuple(k for k in single if k), MEMO_ARGS[:-1],
          recursive=True, evidence={k: f"(λ n ready. {v})" for k, v in single.items()}, label="tuple")
    children = ("expressions_tuple", "expressions_single", "parse_expression")
    choices = native_choices.ordered(children, lambda child, last: choice_evidence(
        child, last, f"known.{child}-found.ensures.tuple n"), "(known.parse_expression.ensures.expr n)")
    facts = native_choices.descending(choices)
    paths(target, "parser/expression", "parse_expressions", pattern_signature("parse_expressions"),
          "ExpressionList", "Expressions", "expression_list_model", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, evidence={k: f"(λ n. {v})" for k, v in facts.items()}, label="tuple")


def binary_operator(target):
    levels = ("BitwiseOr", "BitwiseXor", "BitwiseAnd", "ShiftExpr", "Sum", "Term")
    cases = [f"(_, way.in-{level}.is, grind only way)" for level in levels]
    signature = "fn next_operator(state: &Parser, pos: usize, level: BinaryLevel) -> Option<Operator>"
    paths(target, "parser/expression", "next_operator", signature, "BinaryOperator", "Exact", "binary_operator",
          (), ("state.now", "pos", "level"), evidence=native_rules.branches(cases, "level"))


def power(target):
    file = "parser/expression"
    signature = "fn power_operator(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    tail = {"-then-not-at": "(grind default_tactic)"}
    for ending, proof in hit_outcomes("known.finish.ensures.model", repeat=True).items():
        if ending == "-else-found":
            ending += "-2"
        tail[ending] = f"""((λ _. (known.borrow-parse_factor.new, known.parse_factor-found.result,
            known.parse_factor-found.ensures.prefix, {proof})), grind default_tactic)"""
    facts = child_call("parse_await_primary", tail, "known.parse_await_primary-found.ensures.built")
    paths(target, file, "power_operator", signature, "Power", "Operator", "power_operator_model",
          tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="power")
    paths(target, file, "parse_power", pattern_signature("parse_power"), "Power", "Power", "power_model",
          ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="power",
          evidence=depth_evidence("power_operator", "known.power_operator.ensures.power"))


def sign_choice(target, signature):
    for name, anchor in (("parse_power", pattern_signature("parse_power")), ("unary", signature)):
        ensure_model(target, "parser/expression", anchor, "SignChoice", "Exhausted", MEMO_ARGS[1:-1],
                     recursive=True, label="exhausted")
    call = choice_evidence("unary", "known.parse_power-2.ensures.power",
                           "known.unary-found.ensures.prefix, known.unary-found.ensures.frame.0")
    selected = """(elim known.if-at.branch [
        | inl plus ↦ inl (plus.which-is, grind only (known.at.ensures.value, plus.if-at.is))
        | inr rest ↦ inr (elim rest.if-at-else-at.branch [
          | inl minus ↦ inl (grind only (rest.which-is, minus.which-is),
              grind only (rest.at-else-at.ensures.value, minus.if-at-else-at.is))
          | inr inv ↦ inr (grind only (rest.which-is, inv.which-is),
              grind only (inv.at-else-at-2.ensures.value, inv.if-at-else-at-2.is))
        ])
    ])"""
    facts = {k: f"""(grind default_tactic, inr (known.if-at.which, {selected},
        {v[1:]})""" for k, v in call.items()}
    facts["-else-at"] = """(known.parse_power.ensures.exhausted, inl (grind default_tactic,
        grind default_tactic, grind default_tactic, known.parse_power.ensures.power))"""
    paths(target, "parser/expression", "factor_raw", pattern_signature("factor_raw"), "SignChoice", "Signs",
          "sign_choice", tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="prefix")


def unary(target, *, select_sign=False):
    file = "parser/expression"

    def add(name, model, proof, facts):
        paths(target, file, name, pattern_signature(name), "Unary", model, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="prefix")

    for name, child, model, proof in (("parse_factor", "factor_raw", "Factor", "factor_model"),
                                      ("parse_inversion", "inversion_raw", "Not", "inversion_model")):
        add(name, model, proof, depth_evidence(child, f"known.{child}.ensures.prefix"))
    for name, tags, tail, model, proof in (
        ("factor_raw", ["plus", "minus", "invert"], "parse_power", "Signs", "signs_model"),
        ("inversion_raw", ["Not"], "parse_comparison", "Invert", "invert_model"),
    ):
        if select_sign and name == "factor_raw":
            continue

        def arm(tag, fallback):
            n = tags.index(tag) + 1
            suffix = f"-{n}" if n > 1 else ""
            call = f"(known.unary-found{suffix}.ensures.prefix f model.Unary-{tag}-con refl)"
            return choice_evidence("unary", fallback, call, occurrence=n)

        fallback = "(known.parse_power.ensures.power f)" if tail == "parse_power" else "known.parse_comparison.ensures.chain"
        branches = native_choices.ordered([*tags, tail], arm, fallback)
        add(name, model, proof, {k: f"(λ f. {v})" for k, v in branches.items()})

    signature = pattern_signature("unary").removeprefix("pub(super) ").replace(
        ") -> Step<NodeId>", "    which: Unary,\n) -> Step<NodeId>")
    if select_sign:
        sign_choice(target, signature)
    token = "known.unary_token.result, known.unary_token.ensures.value"

    read = """(elim known.match-which.branch [
            | inl way ↦ inl (way.in-Not.is, (way.borrow-parse_inversion.new, way.parse_inversion-found.result,
                way.parse_inversion-found.ensures.prefix, grind only way.state-is,
                grind only (way.in_ok-found.is, way.found-is)))
            | inr way ↦ inr (grind only way.in-Plus.is, (way.borrow-parse_factor.new, way.parse_factor-found.result,
                way.parse_factor-found.ensures.prefix, grind only way.state-is,
                grind only (way.in_ok-found-2.is, way.found-is)))
          ])"""
    tail = "(known.unary_operator.result, known.unary_operator.ensures.value, known.finish.ensures.model)"
    facts = {"-then-not-at": f"({token}, inr (grind default_tactic))"}
    for key, outcome in hit_outcomes(tail).items():
        if key == "-in_err-found":
            continue
        facts[key] = f"""({token}, inl (grind default_tactic,
          (known.match-which.state, Ok known.match-which.found, {read}, {outcome})))"""
    for child, suffix, case in (("inversion", "", "Not"), ("factor", "-2", "Plus")):
        err = f"known.in_err-found{suffix}"
        side = "inr" if suffix else "inl"
        facts["-in_err-found" + suffix] = f"""({token}, inl (grind default_tactic,
          (known.borrow-parse_{child}.new, known.parse_{child}-found.result,
           {side} (grind only known.in-{case}.is, (_, _, known.parse_{child}-found.ensures.prefix, refl, refl)),
           inl ({err}.field-0, grind default_tactic, grind default_tactic, grind default_tactic))))"""
    evidence = native_choices.descending(facts)
    paths(target, file, "unary", signature, "Unary", "Prefix", "unary_model",
          tuple(k for k in evidence if k), (*MEMO_ARGS[:-1], "which"), recursive=True, evidence=evidence, label="prefix")


def comparisons(target):
    file = "parser/expression"
    signature = "fn compare_operand_start(state: &Parser, pos: usize, which: Compare) -> Option<usize>"
    paths(target, file, "compare_operand_start", signature, "Comparison", "Start", "operand_start_model", (),
          ("state.now", "pos", "which"),
          witnesses=("requires", "compare_second_token.result", "compare_second_token.ensures.value"))
    signature = pattern_signature("compare_pair").removeprefix("pub(super) ").replace(
        ") -> Step<NodeId>", "    which: Compare,\n) -> Step<(CmpOperator, NodeId)>")
    first = "known.compare_first_token.result, known.compare_first_token.ensures.value"
    start = "known.compare_operand_start-start.ensures.model"
    tail = "(known.compare_operator.result, known.compare_operator.ensures.value, grind default_tactic, grind default_tactic)"
    outcomes = hit_outcomes(tail, hit="in-Some-found")
    cases = {"-then-not-at": f"({first}, grind default_tactic, grind default_tactic)",
             "-else-compare_operand_start": f"({first}, λ _. (None, grind default_tactic, grind default_tactic), grind default_tactic)"}
    for ending, proof in outcomes.items():
        cases[ending] = f"""({first},
        (λ seen. (Some known.in-Some.field-0, grind default_tactic,
          (known.args.state.new, known.parse_bitwise_or-found.result,
           (elim (enabled known.in_ok-budget.field-0 (grind default_tactic) known.compare_first_token.result
               known.compare_first_token.ensures.value seen known.in-Some.field-0
               (grind only (known.in-Some.is, {start}))) [
             | inl cached ↦ known.parse_bitwise_or-found.ensures.lookup cached
             | inr fresh ↦ known.parse_bitwise_or-found.ensures.operand fresh.0 fresh.1
           ]), {proof}))),
        grind default_tactic)"""
    evidence = {k: f"(λ enabled. {term})" for k, term in native_choices.descending(cases).items()}
    paths(target, file, "compare_pair", signature, "Comparison", "Compare", "compare_model",
          tuple(k for k in evidence if k), (*MEMO_ARGS[:-1], "which"), recursive=True, evidence=evidence)


def boolean(target):
    file = "parser/expression"
    args = MEMO_ARGS[:-1]

    def tagged(name, model, proof, cases):
        signature = pattern_signature(name).removeprefix("pub(super) ").replace(") ->", "    op: BoolOperator,\n) ->")
        paths(target, file, name, signature, "Boolean", model, proof, tuple(k for k in cases if k),
              (*args, "op"), recursive=True, evidence=cases, label="logic")

    dispatch = """((λ tag ready. elim known.match-op.branch [
        | inl way ↦ grind only (way.value-is, way.parse_inversion.ensures.prefix ready.0 ready.1)
        | inr way ↦ absurd (grind only (tag, way.in-Or.is)) ]),
      λ tag. elim known.match-op.branch [
        | inl way ↦ absurd (grind only (tag, way.in-And.is))
        | inr way ↦ grind only (way.value-is, way.parse_conjunction.ensures.logic) ])"""
    tagged("bool_operand", "Operand", "bool_child", {"": dispatch})
    test = """(known.bool_separator-which.result, known.separator.result, known.bool_separator-which.ensures.value,
         known.separator.ensures.value, {})"""
    cases = {"-then-not-at": test.format("inr (grind default_tactic, (refl, known.end-state))")}
    short = "(inl (grind default_tactic, (refl, known.end-state)))"
    for branch in ("-in_err-sequence", "-then-len-lt2", "-in_err-values", ""):
        result, post = "Ok known.in_ok-sequence.field-0", short
        if branch == "-in_err-sequence":
            result, post = "Err known.in_err-sequence.field-0", "(refl, known.end-state)"
        elif branch != "-then-len-lt2":
            value = "Err known.in_err-values.field-0" if branch else "Ok known.in_ok-values.field-0"
            finish = "(refl, known.end-state)" if branch else "known.finish.ensures.model"
            variant = "err" if branch else "ok"
            post = f"""(inr (grind only (known.len.ensures.value, known.if-len-lt2.is), (known.borrow-add_list.new, {value},
             grind only (known.deref.ensures.value, known.in_{variant}-values.is, known.add_list-values.ensures.model),
             {finish})))"""
        status = "err" if branch == "-in_err-sequence" else "ok"
        cases[branch] = test.format(f"""inl (grind default_tactic,
          (known.first_item.result, known.borrow-repeat_separated.new, {result},
           known.first_item.ensures.model,
           grind only (known.in_{status}-sequence.is, known.repeat_separated-sequence.ensures.model), {post}))""")
    tagged("bool_op", "Logical", "logical_model",
           {k: f"(known.borrow-bool_operand.new, known.bool_operand-found.result, known.bool_operand-found.ensures.logic, {v})"
            for k, v in hit_outcomes(cases).items()})
    for name, result, proof in (("conjunction_raw", "Both", "and_body"), ("disjunction_raw", "Either", "or_body")):
        paths(target, file, name, pattern_signature(name), "Boolean", result, proof, (), args,
              recursive=True, evidence="known.bool_op.ensures.logic", label="logic")
    paths(target, file, "parse_conjunction", pattern_signature("parse_conjunction"), "Boolean", "And", "and_entry",
          ("-in_err-budget",), args, recursive=True, label="logic",
          evidence=depth_evidence("conjunction_raw", "known.conjunction_raw.ensures.logic"))


def comparison_entry(target):
    file = "parser/expression"
    header = "fn compare(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    skip = "grind only (known.can_skip_comparison.ensures.model, known.if-can_skip_comparison.is)"
    outcomes = hit_outcomes({
        "-then-can_skip_comparison": f"inl ({skip}, refl, known.end-state)",
        "": f"inr ({skip}, known.compare_tail.ensures.model)",
    })
    left = """(λ available. elim available [
          | inl cached ↦ known.parse_bitwise_or-found.ensures.lookup cached
          | inr fresh ↦ known.parse_bitwise_or-found.ensures.operand fresh.0 fresh.1
        ])"""
    cases = {k: f"""(known.borrow-parse_bitwise_or.new, known.parse_bitwise_or-found.result,
        {left}, {v})""" for k, v in outcomes.items()}
    paths(target, file, "compare", header, "ComparisonEntry", "Compare", "compare_entry",
          tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases, label="chain")
    paths(target, file, "parse_comparison", pattern_signature("parse_comparison"), "ComparisonEntry", "Comparison",
          "comparison_model", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="chain",
          evidence=depth_evidence("compare", "known.compare.ensures.chain"))


def augassign(target):
    signature = """pub(super) fn parse_augassign(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    _budget: usize,
) -> Step<Operator>"""
    branches = ("-then-at", *(f"-then-at-{n}" for n in range(2, 14)))
    evidence = {}
    for skipped, branch in enumerate((*branches, "")):
        hit = "inl (grind default_tactic)" if branch else "grind default_tactic"
        row = "inr (grind default_tactic, " * skipped + hit + ")" * skipped
        evidence[branch] = f"(grind default_tactic, {row})"
    paths(target, "parser/statement", "parse_augassign", signature, "Augassign", "Exact", "augassign_model",
          branches, ("state.old", "state.new", "pos"), evidence=evidence)


def single_node(target):
    pair = ("state.old", "state.new", "pos")
    miss = {"-then-not-at": "(inr (grind default_tactic))"}
    paths(target, "parser/import", "dotted_name_node",
          "fn dotted_name_node(state: &mut Parser, pos: usize, end: usize) -> Step<NodeId>",
          "SingleNode", "Dotted", "dotted_node", (), (*pair, "end"),
          witnesses=("node_range-id.result", "node_range-id.ensures.model"), evidence="known.finish.ensures.model")
    paths(target, "parser/import", "dotted_name_first",
          "fn dotted_name_first(state: &mut Parser, pos: usize) -> Step<NodeId>",
          "SingleNode", "First", "dotted_first", tuple(miss), pair,
          evidence={**miss, "": "(inl (grind default_tactic, known.dotted_name_node.ensures.model))"})
    paths(target, "parser/pattern", "match_singleton",
          "fn match_singleton(state: &mut Parser, pos: usize, which: Singleton) -> Step<NodeId>",
          "SingleNode", "Match", "singleton_match", tuple(miss), (*pair, "which"),
          witnesses=("singleton_token.result", "singleton_token.ensures.value"),
          evidence={**miss, "": """(inl (grind default_tactic,
        (known.node_range.result, known.singleton_kind.result, known.node_range.ensures.model,
         known.singleton_kind.ensures.value, known.finish.ensures.model)))"""})


def prefix_end(target):
    module = "Rattle.seedbed_python.specs.PrefixEnd"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-prefix_end = record {
  loop-index = λ now. now.args.range.start ≤ now.index ×
      (now.args.range.start < now.index → now.index ≤ length now.source.now);"""
    new = old[:-1] + " ×\n      TrackLetters now.args.source.now now.args.range now.index;"
    file.write_text(f"from {module} use Track as TrackLetters\n" + link.replace_once(file.read_text(), old, new))
    signature = "fn prefix_end(source: &[u8], range: TextRange) -> usize"
    read = """(way.element-source.value, way.element-source.is,
        grind only (way.if-is_letter.is, way.is_letter.ensures.model))"""
    paths(target, "parser/string", "prefix_end", signature, "PrefixEnd", "End", "end_letters",
          (), ("source.now", "range"), witnesses=("loop-index.invariant.2",),
          evidence=f"""(elim known.not-then-index-end.branch [
      | inl past_range ↦ inl (grind default_tactic)
      | inr inside ↦ elim inside [
          | inl past_source ↦ inl (grind default_tactic)
          | inr way ↦ inr {read}
        ]
    ])""")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use start_letters, more_letters\n{needs}")
    inputs = "known.args.source.now known.args.range"
    for ending, proof in (
        ("init", f"start_letters {inputs}"),
        ("preserved", f"""more_letters {inputs} known.loop-index.index known.index.result
    known.loop-index.invariant.2 (grind default_tactic) {read.replace("way.", "known.")} known.index.is"""),
    ):
        goal = f"parser-string-prefix_end-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = (grind default_tactic, grind default_tactic, {proof})
"""
    lib.write_text(text)


def prefix_has(target):
    module = "Rattle.seedbed_python.specs.PrefixHas"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-prefix_has = record {
  loop-index = λ now. now.args.range.start ≤ now.index;"""
    new = old[:-1] + """ ×
      TrackHas now.args.source.now now.args.range now.args.lower now.args.upper now.end now.index;"""
    file.write_text(f"from {module} use Track as TrackHas\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "range", "lower", "upper")
    signature = "fn prefix_has(source: &[u8], range: TextRange, lower: u8, upper: u8) -> bool"
    paths(target, "parser/string", "prefix_has", signature, "PrefixHas", "Has", "end_has",
          ("-then-source-upper",), args, witnesses=("prefix_end-end.result", "loop-index.index", "loop-index.invariant.1"))
    paths(target, "parser/string", "string_kind", "fn string_kind(source: &[u8], range: TextRange) -> LiteralKind",
          "PrefixHas", "Kind", "string_kind_model", (), args[:2],
          witnesses=("prefix_has.result", "prefix_has.ensures.model"))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_has, skip_has\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"begin_has {inputs} known.prefix_end-end.result known.prefix_end-end.ensures.model"),
        ("preserved", f"""skip_has {inputs} known.prefix_end-end.result known.loop-index.index known.index.result
    known.loop-index.invariant.1 (grind default_tactic)"""),
    ):
        goal = f"parser-string-prefix_has-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = (grind default_tactic, {proof})
"""
    lib.write_text(text)


def unicode_marker(target):
    signature = "fn unicode_marker(source: &[u8], range: TextRange) -> Option<Literal>"
    paths(target, "parser/string", "unicode_marker", signature, "UnicodeMarker", "Marker", "marker_model",
          (), ("source.now", "range"))


def float_mark(target):
    module = "Rattle.seedbed_python.specs.FloatMark"
    file = target / "proofs/Invariants.antt"
    old = """parser-action-has_float_mark = record {
  loop-index = λ now. numeric.Track now.args.source.now now.args.start now.args.end now.index;"""
    new = old[:-1] + """ ×
      TrackMark now.args.source.now now.args.start now.args.end now.index;"""
    file.write_text(f"from {module} use Track as TrackMark\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "start", "end")
    paths(target, "parser/action", "has_float_mark", "fn has_float_mark(source: &[u8], start: usize, end: usize) -> bool",
          "FloatMark", "Mark", "mark_model", ("-then-byte-eq69",), args,
          witnesses=("loop-index.index", "loop-index.invariant.1"))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use initial, skip\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    existing = "known.loop-index.invariant"
    parts = {
        "loop-index-init": f"initial {inputs}",
        "loop-index-preserved": f"""skip {inputs} known.loop-index.index known.index.result
      known.loop-index.invariant.1 (grind default_tactic)""",
        "returns-then-byte-eq69-clause-exact": None,
        "returns-clause-exact": None,
    }
    for role, extra in parts.items():
        goal = f"parser-action-has_float_mark-{role} known =\n    "
        body = text.split(goal, 1)[1].split("\n\n", 1)[0].rstrip()
        native = body if role == "loop-index-init" else link.replace_once(body, existing, existing + ".0")
        proof = f"({native},\n     {extra})" if extra else native
        text = link.replace_once(text, goal + body, goal + proof)
    lib.write_text(text)


def numeric_kind(target):
    early = dict.fromkeys(("-then-end-len", "-then-last-eq74", "-then-base-eq66"), "(grind default_tactic)")
    leading = """(grind default_tactic, λ _. (grind default_tactic, λ _.
        (λ _. (grind default_tactic, λ _. (known.only_zeros.result, known.only_zeros.ensures.model,
         grind default_tactic)), grind default_tactic)))"""
    checked = """(grind default_tactic, λ _. (grind default_tactic, λ _.
        (grind default_tactic, λ _. (known.has_float_mark.result, known.has_float_mark.ensures.model,
         grind default_tactic))))"""
    cases = {**early, "-then-only_zeros": leading, "-then-source-eq48": leading, "-then-has_float_mark": checked}
    paths(target, "parser/action", "number_kind", "fn number_kind(source: &[u8], range: TextRange) -> LiteralKind",
          "NumericKind", "Number", "kind_model", tuple(cases), ("source.now", "range"), evidence={**cases, "": checked})


def numbers(target):
    args = ("source.now", "state.old", "state.new", "pos")
    paths(target, "parser/action", "add_number",
          "pub(super) fn add_number(source: &[u8], state: &mut Parser, pos: usize) -> Step<NodeId>",
          "NumberNodes", "Add", "add_number_model", (), args, recursive=True,
          witnesses=("node_range-range.result", "number_kind-kind.result", "node_range-range.ensures.model",
                     "number_kind-kind.ensures.model"), evidence="known.push_constant.ensures.model")
    evidence = {
        "-in_err-descend": "(grind default_tactic)",
        "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
        "": """(grind default_tactic, λ _. inl (grind default_tactic,
        (grind default_tactic, known.add_number.ensures.model)))""",
    }
    for kind in ("real", "imaginary"):
        fn = f"parse_{kind}_number"
        paths(target, "parser/pattern", fn, pattern_signature(fn), "NumberNodes", kind.title(), f"{kind}_model",
              ("-in_err-descend", "-then-not-at"), (*args, "budget"), evidence=evidence)


def name_actions(target):
    pair = ("state.old", "state.new")
    add = """pub(super) fn add_name(
    state: &mut Parser,
    ctx: ExprContext,
    pos: usize,
) -> Result<NodeId, ParseError>"""
    paths(target, "parser/action", "add_name", add, "NameActions", "Add", "name_model", (), (*pair, "ctx", "pos"),
          witnesses=("node_range-range.result", "borrow-push.new", "node_range-range.ensures.model",
                     "push.ensures.model"), recursive=True)
    paths(target, "parser/action", "store_name",
          "pub(super) fn store_name(state: &mut Parser, pos: usize) -> Result<NodeId, ParseError>",
          "NameActions", "Store", "store_model", (), (*pair, "pos"), recursive=True,
          evidence="known.add_name.ensures.model")
    conversion = """pub(super) fn parse_fstring_conversion(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId>"""
    called = """(grind default_tactic, λ _.
        ((λ _. (known.add_name-name.result, grind default_tactic, known.add_name-name.ensures.model,
          grind default_tactic)), grind default_tactic))"""
    skip = dict.fromkeys(("-in_err-descend", "-then-not-at"), "(grind default_tactic)")
    paths(target, "parser/string", "parse_fstring_conversion", conversion, "NameActions", "Conversion",
          "conversion_model", (*skip, "-in_err-name"), (*pair, "pos", "budget"),
          evidence={**skip, "-in_err-name": called, "": called})


def string_entry(target):
    header = "fn single_string(state: &Parser, pos: usize) -> bool"
    paths(target, "parser/string", "single_string", header, "StringEntry", "Single", "single_string_model",
          (), ("state.now", "pos"))
    calls = {
        "-then-single_string": "(inl (grind default_tactic, known.parse_string.ensures.model))",
        "": "(inr (grind default_tactic, known.strings_full.ensures.model))",
    }
    paths(target, "parser/string", "strings_raw", pattern_signature("strings_raw"), "StringEntry", "Raw",
          "strings_raw_model", ("-then-single_string",), MEMO_ARGS[:-1], recursive=True, evidence=calls,
          witnesses=("single_string.result", "single_string.ensures.model"))
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::Strings") != 1:
        raise ValueError("unexpected string dispatch")
    child = dispatch_proof(arms, "Strings", "strings_raw")
    paths(target, "parser", "memo_dispatch", header, "StringEntry", "Dispatch", "dispatch_strings",
          (), MEMO_ARGS, recursive=True, label="strings", evidence=f"({child})")
    paths(target, "parser", "memoized", memo_signature("memoized"), "StringEntry", "Lookup", "lookup_strings",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="strings", evidence=memo_evidence("strings"),
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    paths(target, "parser/string", "parse_strings", pattern_signature("parse_strings"),
          "StringEntry", "Strings", "strings_entry_model", ("-in_err-budget", "-then-single_string"), MEMO_ARGS[:-1],
          recursive=True, label="strings", evidence=bypass_evidence(
              "(λ _. known.parse_string.ensures.model)", "known.memoized.ensures.strings", "-then-single_string"))


def string_fallback(target):
    failed = "inl (known.in_err-sequence.field-0, known.in_err-sequence.is, refl, known.end-state)"
    unchanged = "inl (known.if-end-pos.is, (known.no_match.ensures.value, known.end-state))"
    templates = """inr (known.if-end-pos.is,
        grind only (known.deref.ensures.value, known.concatenate_tstrings.ensures.model))"""
    sequence = "inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is, {})"
    join = """inl (known.if-end-pos.is,
        grind only (known.deref.ensures.value, known.concatenate_strings.ensures.model))"""
    for name, child, result, proof, present, missing in (
        ("template_strings", "repeat_tstring", "Template", "template_fallback",
         sequence.format(unchanged), sequence.format(templates)),
        ("strings_full", "repeat_string_part", "Full", "strings_fallback",
         sequence.format(join), sequence.format("inr (known.if-end-pos.is, known.template_strings.ensures.model)")),
    ):
        loop = f"known.{child}-sequence"
        call = f"""known.new.result known.new.ensures.value known.borrow-{child}.new
    {loop}.result {loop}.ensures.model {loop}.ensures.emission"""
        if child == "repeat_string_part":
            call += f" {loop}.ensures.frame.0"
        cases = {"-in_err-sequence": failed, "-then-end-pos": present, "": missing}
        paths(target, "parser/string", name, native_atoms.signature(name), "StringFallback", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
              evidence={k: f"{call} ({term})" for k, term in cases.items()})


def string_runs(target):
    for name, child, variant in (
        ("repeat_string_part", "string_part", "Parts"),
        ("repeat_tstring", "parse_tstring", "Templates"),
    ):
        repeat_nodes(target, "parser/string", name, child, "StringRuns", variant.lower(), variant=variant)


def string_choice(target):
    evidence = choice_evidence("parse_fstring", "known.parse_string.ensures.model",
                               "known.parse_fstring-found.ensures.model ready.0 ready.1")
    paths(target, "parser/string", "string_part", native_atoms.signature("string_part"),
          "StringChoice", "Part", "part_choice", ("-in_err-found", "-in-Some"), MEMO_ARGS[:-1],
          recursive=True, evidence={key: f"(λ ready. {term})" for key, term in evidence.items()})


def string_start(target):
    def link_start(name, model, proof, facts, args=MEMO_ARGS[:-1], recursive=True):
        header = native_atoms.signature(name) if name == "string_part" else pattern_signature(name)
        paths(target, "parser/string", name, header, "StringStart", model, proof, tuple(k for k in facts if k),
              args, recursive=recursive, evidence=facts, label="opening")

    seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
    plain = dict.fromkeys(("-in_err-descend", "-then-not-at", "-in_err-node"), "(inr (grind default_tactic))")
    plain[""] = f"""(inl (({seen}), (record {{ range = known.element-value.value.range;
        kind = known.string_kind-kind.result }}), known.unicode_marker.result, known.add_literal-node.result,
        known.add_literal-node.ensures.model.1,
        λ h eq. grind only (eq, known.in_ok-node.is, known.matched.ensures.value)))"""
    link_start("parse_string", "Plain", "plain_start", plain, ("state.old", "state.new", "pos"), False)
    paths_after_open = ("-in_err-sequence", "-then-not-at-2", "-in_err-values", "-in_err-list", "")
    raw = dict.fromkeys(paths_after_open, f"(inl ({seen}))")
    raw["-then-not-at"] = "(inr (grind default_tactic))"
    link_start("tstring_raw", "Raw", "raw_template_start", raw, ("state.old", "state.new", "pos"))
    link_start("parse_tstring", "Template", "template_start",
               native_choices.descending({"": "known.tstring_raw.ensures.opening"}))
    formatted = dict.fromkeys(paths_after_open, f"(λ away. absurd (away ({seen})))")
    formatted["-then-not-at"] = "(λ _. grind default_tactic)"
    link_start("parse_fstring", "Formatted", "formatted_start", native_choices.descending(formatted))

    start = "(known.parse_fstring-found.ensures.opening ready)"
    cases = choice_evidence("parse_fstring", "known.parse_string.ensures.model", start + ".0")
    proof = {
        "-in_err-found": f"(λ ready. ({cases['-in_err-found']}, λ h eq. absurd (grind default_tactic)))",
        "-in-Some": f"(λ ready. absurd ({start}.1 known.in-Some.field-0 (grind default_tactic)))",
        "": f"""(λ ready. ({cases[""]}, λ h ok.
            let a = known.parse_string.ensures.opening h ok in
            (grind only (known.parse_fstring-found.ensures.frame.0, a.0), a.1, a.2)))""",
    }
    link_start("string_part", "Part", "string_part_model", proof)


def first_constant(target):
    header = "fn first_constant(state: &Parser, parts: &[NodeId]) -> (LiteralKind, Option<Literal>)"
    first = """(inr (known.element-parts.value, grind default_tactic, known.element-parts.is,
        known.shape_of.result, known.shape_of.ensures.model, elim known.match-shape_of.branch [
          | inl way ↦ grind default_tactic
          | inr way ↦ elim way.in-Joined.is [
              | inl joined ↦ grind default_tactic
              | inr other ↦ grind default_tactic
            ]
        ]))"""
    facts = {"-then-is_empty": "(inl (grind default_tactic))", "": first}
    paths(target, "parser/string", "first_constant", header, "FirstConstant", "First", "first_constant_model",
          tuple(k for k in facts if k), ("state.now", "parts.now"), evidence=facts)


def concatenate_constants(target):
    header = """fn concatenate_constants(
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId>"""
    one = """(inl (grind default_tactic, known.element-parts.value, known.element-parts.is,
        known.matched.ensures.value, known.end-state))"""
    many = """(inr (grind default_tactic, known.first_constant-kind.result, known.first_constant-kind.ensures.model,
        known.node_range-range.result, known.node_range-range.ensures.model,
        known.add_literal-node.result, known.add_literal-node.ensures.model.0, grind default_tactic))"""
    facts = {"-then-len-eq1": one, "-in_err-node": many, "": many}
    paths(target, "parser/string", "concatenate_constants", header, "JoinConstants", "Join", "join_constants_model",
          tuple(k for k in facts if k), ("state.old", "state.new", "parts.now", "pos", "end"), evidence=facts)


def joined_parts(target):
    module = "Rattle.seedbed_python.specs.JoinedParts"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-any_joined = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-string-any_joined = record {
  loop-index = λ now. TrackJoined now.args.state.now now.args.parts.now now.index;"""
    file.write_text(f"from {module} use Track as TrackJoined\n" + link.replace_once(file.read_text(), old, new))
    seen = """(grind default_tactic, known.element-parts.value, known.element-parts.is,
        known.shape_of.result, known.shape_of.ensures.model, grind default_tactic)"""
    skipped = seen.replace("model, grind default_tactic", """model, elim known.in-Constant.is [
          | inl constant ↦ grind default_tactic
          | inr other ↦ grind default_tactic
        ]""")
    args = ("state.now", "parts.now")
    paths(target, "parser/string", "any_joined", "fn any_joined(state: &Parser, parts: &[NodeId]) -> bool",
          "JoinedParts", "Scan", "joined_scan_model", ("-in-Joined",), args,
          witnesses=("loop-index.index", "loop-index.invariant"),
          evidence={"-in-Joined": f"(inl ({seen}, refl))", "": "(inr (grind default_tactic))"})
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as joinedparts\n{needs}")
    inputs = "known.args.state.now known.args.parts.now"
    for ending, proof in (
        ("init", f"joinedparts.initial {inputs}"),
        ("preserved", f"""joinedparts.skip {inputs} known.loop-index.index known.index.result
    known.loop-index.invariant {skipped} (grind default_tactic)"""),
    ):
        goal = f"parser-string-any_joined-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
    header = """fn concatenate_strings(
    source: &[u8],
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId>"""
    facts = {branch: f"(inr (grind default_tactic, {call}))"
             for branch, call in join_calls("flatten_parts", bundled=True).items()}
    facts["-then-not-any_joined"] = "(inl (grind default_tactic, known.concatenate_constants.ensures.model))"
    paths(target, "parser/string", "concatenate_strings", header, "JoinedParts", "Concat", "concat_model",
          tuple(k for k in facts if k), ("source.now", "state.old", "state.new", "parts.now", "pos", "end"),
          witnesses=("any_joined.result", "any_joined.ensures.model"), evidence=facts)


def piece_domain(kind, middle=False):
    return "Replacement", "formatted" if kind == "f" else "middle_t" if middle else "format_t"


def string_pieces(target):
    def link_piece(name, model, proof, facts, label="model", domain=None):
        paths(target, "parser/string", name, pattern_signature(name), "StringPieces", model, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label=label, domain=domain)

    formatted = "parse_fstring_replacement_field"
    interpolation = "parse_tstring_replacement_field"
    nested = "parse_tstring_format_spec_replacement_field"
    seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
    entered = ("-in_err-found", "-else-found", "-in_err-found-2", "-in_err-found-3", "-then-not-at-2", "")
    opening = dict.fromkeys(entered, f"(λ away. absurd (away ({seen})))")
    opening["-then-not-at"] = "(λ _. grind default_tactic)"
    for name, model, proof in (
        (formatted, "Formatted", "formatted_field_start"),
        (interpolation, "Interpolation", "interpolation_start"),
        (nested, "Nested", "nested_field_start"),
    ):
        link_piece(name, model, proof, native_choices.descending(opening), "opening")

    def guarded(cases):
        return {key: f"(λ ready. {term})" for key, term in native_choices.descending(cases).items()}

    def selected(name, selector, bound):
        call = f"known.{name}" + ("-found" if bound else "")
        state = f"known.borrow-{name}.new" if bound else "known.args.state.new"
        return f"""(replacement.choose_{selector} known.args.source.now known.args.state.old {state}
            known.args.pos known.in_ok-budget.field-0 {call}.result
            (λ base. ({call}.ensures.opening base).0) {call}.ensures.model level
            (ready known.in_ok-budget.field-0 (grind default_tactic)))"""

    constant = f"""inl ({seen}, (grind only (known.at.ensures.bound, known.if-not-at.is),
            known.add_constant.ensures.model))"""
    missing = f"inr ({seen}, (grind default_tactic))"
    test = "grind only (known.at.ensures.value, known.if-at.is)"
    for kind, field, spec in (("f", formatted, formatted), ("t", interpolation, nested)):
        start = selected(field, kind, True)
        cases = choice_evidence(field, constant, start)
        cases["-then-not-at"] = choice_evidence(field, missing, start)[""]
        link_piece(f"parse_{kind}string_middle", kind.upper() + "Middle", f"{kind}_middle_model",
                   guarded(cases), domain=piece_domain(kind, middle=True))
        fallback = selected(spec, "f" if kind == "f" else "inner", False)
        cases = {
            "-then-at": f"inl ({test}, (known.at.ensures.bound known.if-at.is, known.add_constant.ensures.model))",
            "": f"inr ({test}, {fallback})",
        }
        link_piece(f"parse_{kind}string_format_spec", kind.upper() + "Format", f"{kind}_format_model",
                   guarded(cases), domain=piece_domain(kind))


def piece_runs(target):
    for name, child, variant, rule in (
        ("repeat_fstring_middle", "parse_fstring_middle", "FMiddle", "f_middle"),
        ("repeat_tstring_middle", "parse_tstring_middle", "TMiddle", "t_middle"),
        ("repeat_format_spec", "parse_fstring_format_spec", "FFormat", "f_format"),
        ("repeat_tstring_format_spec", "parse_tstring_format_spec", "TFormat", "t_format"),
    ):
        repeat_nodes(target, "parser/string", name, child, "PieceRuns", rule, variant=variant)


def string_items(target):
    header = "fn node_item(state: &Parser, node: NodeId) -> Item"
    shape = """(elim known.match-shape_of.branch [
      | inl way ↦ grind default_tactic
      | inr way ↦ elim way.in-Joined.is [
          | inl joined ↦ grind default_tactic
          | inr other ↦ grind default_tactic
        ]
    ])"""
    paths(target, "parser/string", "node_item", header, "StringItems", "Entry", "node_item_model",
          (), ("state.now", "node"), witnesses=("shape_of.result", "shape_of.ensures.model"), evidence=shape)
    module = "Rattle.seedbed_python.specs.StringItems"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-nodes_items = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-string-nodes_items = record {
  loop-index = λ now. TrackItems now.args.state.now now.args.items now.args.nodes.now now.items now.index;"""
    file.write_text(f"from {module} use Track as TrackItems\n" + link.replace_once(file.read_text(), old, new))
    header = "fn nodes_items(state: &Parser, items: Vec<Item>, nodes: &[NodeId]) -> Vec<Item>"
    args = ("state.now", "items", "nodes.now")
    paths(target, "parser/string", "nodes_items", header, "StringItems", "Items", "nodes_items_model", (), args,
          witnesses=("loop-index.items", "loop-index.index", "loop-index.invariant"), evidence="refl (grind default_tactic)")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as stringitems\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"stringitems.begin_items {inputs}"),
        ("preserved", f"""stringitems.keep_items {inputs}
    known.loop-index.items known.loop-index.index known.loop-index.invariant
    known.element-nodes.value (grind default_tactic) known.element-nodes.is
    known.node_item.result known.node_item.ensures.model known.borrow-push.new known.index.result
    known.push.ensures.value (grind default_tactic)
    (grind only (known.ranges-loop-index.items-facts.0, known.wide_words.address_space))"""),
    ):
        goal = f"parser-string-nodes_items-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def literal_run(target):
    module = "Rattle.seedbed_python.specs.LiteralRun"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-run_end_loop = record {
  loop-end = λ now. now.args.from ≤ now.end × now.end ≤ length now.items.now;"""
    new = old[:-1] + " ×\n      LiteralTrack now.args.items.now now.args.from now.end;"
    file.write_text(f"from {module} use Track as LiteralTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("items.now", "from")
    end = """(elim known.not-then-end-len.branch [
      | inl limit ↦ inl (grind default_tactic)
      | inr way ↦ inr (grind default_tactic, way.element-items.value, way.element-items.is,
          grind only (way.is_some.ensures.value, way.if-is_some.is))
    ])"""
    paths(target, "parser/string", "run_end_loop", "fn run_end_loop(items: &[Item], from: usize) -> usize",
          "LiteralRun", "Loop", "run_loop_model", (), args, witnesses=("loop-end.invariant.2",), evidence=end)
    paths(target, "parser/string", "run_end", "fn run_end(items: &[Item], from: usize) -> usize",
          "LiteralRun", "End", "run_end_model", (), args,
          witnesses=("requires", "element-items.value", "element-items.is"),
          evidence="""(elim known.match-literal.branch [
      | inl way ↦ inl (grind default_tactic)
      | inr way ↦ inr (grind default_tactic, grind only (way.run_end_loop.ensures.model, known.end.is, way.value-is))
    ])""")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as literalrun\n{needs}")
    inputs = "known.args.items.now known.args.from"
    for ending, proof in (
        ("init", f"(grind default_tactic, grind default_tactic, literalrun.start_run {inputs})"),
        ("preserved", f"""(grind default_tactic, grind default_tactic,
    literalrun.next_literal {inputs} known.loop-end.end known.end.result known.loop-end.invariant.2
        (grind default_tactic, known.element-items.value, known.element-items.is,
         grind only (known.is_some.ensures.value, known.if-is_some.is)) (grind default_tactic))"""),
    ):
        goal = f"parser-string-run_end_loop-loop-end-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def empty_items(target):
    module = "Rattle.seedbed_python.specs.EmptyItems"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-all_empty = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-string-all_empty = record {
  loop-index = λ now. EmptyTrack now.args.items.now now.args.from now.args.to now.index;"""
    file.write_text(f"from {module} use Track as EmptyTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("items.now", "from", "to")
    seen = """(grind default_tactic, known.element-items.value, known.element-items.is,
        grind only known.if-not-empty.is)"""
    header = "fn all_empty(items: &[Item], from: usize, to: usize) -> bool"
    paths(target, "parser/string", "all_empty", header, "EmptyItems", "Empty", "all_empty_model",
          ("-then-not-empty",), args, witnesses=("loop-index.index", "loop-index.invariant", "requires"),
          evidence={"-then-not-empty": f"(inr ({seen}, refl))", "": "(inl (grind default_tactic))"})
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as emptyitems\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"emptyitems.begin_empty {inputs}"),
        ("preserved", f"""emptyitems.keep_empty {inputs} known.loop-index.index known.index.result
    known.loop-index.invariant known.requires {seen} (grind default_tactic)"""),
    ):
        goal = f"parser-string-all_empty-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def fold_run(target):
    header = """fn fold_run(
    state: &mut Parser,
    items: &[Item],
    from: usize,
    to: usize,
    values: Vec<NodeId>,
) -> Result<Vec<NodeId>, ParseError>"""
    args = ("state.old", "state.new", "items.now", "from", "to", "values")
    room = "(grind only (known.ranges.values-facts.0, known.wide_words.address_space))"
    first = "(Some known.in-Some.field-0) (grind default_tactic)"
    scan = "grind only (known.all_empty.ensures.model, known.if-all_empty.is)"
    keep = "(grind default_tactic, grind default_tactic)"
    more = f"{first} (inr ({scan}, "
    merge = more + """inr (grind default_tactic, (known.element-items-2.value, known.element-items-2.is,
        known.match-literal-2.end, (elim known.match-literal-2.branch [
          | inl way ↦ grind only (way.in-Some-literal.is, way.end-is)
          | inr way ↦ grind only (way.in-None-literal.is, way.end-is)
        ]), known.add_literal-merged.result, known.add_literal-merged.ensures.model.0, grind default_tactic))))"""
    paths(target, "parser/string", "fold_run", header, "FoldRun", "Fold", "fold_run_model",
          ("-else-literal", "-then-all_empty", "-then-to-add", "-in_err-merged"), args,
          witnesses=("requires", "element-items.value", "element-items.is"),
          evidence={branch: f"{room} {proof}" for branch, proof in {
              "-else-literal": f"None (grind default_tactic) {keep}",
              "-then-all_empty": f"{first} (inl ({scan}, grind default_tactic, grind default_tactic))",
              "-then-to-add": more + f"inl (grind default_tactic, {keep})))",
              "-in_err-merged": merge,
              "": merge,
          }.items()})


def fold_items(target):
    module = "Rattle.seedbed_python.specs.FoldItems"
    inv = target / "proofs/Invariants.antt"
    old = """parser-string-fold_items = record {
  loop-index = λ now. Preserves now.args.state.old now.state.old;"""
    new = old[:-1] + """ ×
      TrackFold now.args.state.old now.args.items.now now.state.old now.values now.index;"""
    inv.write_text(f"from {module} use Track as TrackFold\n" + link.replace_once(inv.read_text(), old, new))
    header = "fn fold_items(state: &mut Parser, items: &[Item]) -> Result<Vec<NodeId>, ParseError>"
    args = ("state.old", "items.now", "state.new")
    ensure_model(target, "parser/string", header, "FoldItems", "Folded", args)
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as folditems\n{needs}")
    start = "known.args.state.old known.args.items.now"
    current = """known.loop-index.state known.loop-index.values known.loop-index.index
    known.loop-index.invariant.1"""
    run = f"""{current} known.run_end-end.result known.borrow-fold_run.new known.fold_run-values.result
    (grind default_tactic) known.run_end-end.ensures.model known.fold_run-values.ensures.model"""
    for ending, proof in (
        ("loop-index-init", f"(grind default_tactic, grind only (known.new-values.ensures.value, folditems.begin_fold {start}))"),
        ("loop-index-preserved", f"""(grind only (known.loop-index.invariant.0, known.fold_run-values.ensures.frame),
    folditems.keep_fold {start} {run} known.in_ok-values.field-0 known.in_ok-values.is)"""),
        ("returns-in_err-values-clause-model", f"""folditems.fail_fold {start} known.args.state.new _
    {run} known.in_err-values.field-0 known.in_err-values.is refl known.end-state"""),
        ("returns-clause-model", f"""folditems.finish_fold {start} known.args.state.new _
    {current} (grind default_tactic) refl known.end-state"""),
    ):
        goal = f"parser-string-fold_items-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def fill_lists(target):
    module = "Rattle.seedbed_python.specs.FillLists"
    inv = target / "proofs/Invariants.antt"
    old = """parser-string-fill_lists = record {
  loop-index = λ now. Preserves now.args.state.old now.state.old;"""
    new = old[:-1] + """ ×
      TrackFill now.args.state.old now.args.filler now.args.count now.state.old now.index;"""
    inv.write_text(f"from {module} use Track as TrackFill\n" + link.replace_once(inv.read_text(), old, new))
    header = "fn fill_lists(state: &mut Parser, filler: NodeId, count: usize) -> Result<(), ParseError>"
    args = ("state.old", "filler", "count", "state.new")
    current = """(record known.args.state.old { arena = record known.args.state.old.arena {
        lists = known.loop-index.state-arena-lists } }) known.loop-index.index known.loop-index.invariant.1"""
    paths(target, "parser/string", "fill_lists", header, "FillLists", "Fill", "fill_lists_model",
          ("-in-Err",), args, evidence={
              "-in-Err": f"{current} known.end-state (inr (grind default_tactic))",
              "": f"{current} known.end-state (inl (grind default_tactic))",
          })
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as filllists\n{needs}")
    start = "known.args.state.old known.args.filler known.args.count"
    for ending, proof in (
        ("init", f"(grind default_tactic, filllists.begin_fill {start})"),
        ("preserved", f"""(grind default_tactic, filllists.keep_fill {start}
    {current} _ known.index.result
    (grind default_tactic) (grind only (known.ranges.count, known.wide_words.address_space))
    (grind default_tactic) (grind default_tactic) (grind default_tactic))"""),
    ):
        goal = f"parser-string-fill_lists-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def room_for(target):
    header = """fn room_for(
    state: &mut Parser,
    filler: NodeId,
    length: usize,
    extra: usize,
) -> Result<(), ParseError>"""
    args = ("state.old", "state.new", "filler", "length", "extra")
    large = """(elim known.not-then-extra-capacity.branch [
      | inl way ↦ grind default_tactic
      | inr way ↦ grind default_tactic
    ])"""
    first = f"(inr ({large}, known.borrow-fill_lists.new, "
    both = first + """(Ok known.in_ok-fill_lists.field-0),
        grind only (known.fill_lists.ensures.model, known.in_ok-fill_lists.is),
        (known.fill_lists-2.result, known.fill_lists-2.ensures.model, grind default_tactic)))"""
    paths(target, "parser/string", "room_for", header, "RoomFor", "Room", "room_for_model",
          ("-then-length-sub", "-in_err-fill_lists", "-in_err-fill_lists-2"), args, evidence={
              "-then-length-sub": "(inl (grind default_tactic))",
              "-in_err-fill_lists": first + "known.fill_lists.result, known.fill_lists.ensures.model, grind default_tactic))",
              "-in_err-fill_lists-2": both,
              "": both,
          })


def template_part(target):
    header = """fn template_part_items(
    state: &mut Parser,
    items: Vec<Item>,
    part: NodeId,
) -> Result<Vec<Item>, ParseError>"""
    args = ("state.old", "state.new", "items", "part")
    common = """(elim known.match-template_list.branch [
      | inl way ↦ grind only (way.in-Some.is, way.list_items-nodes.ensures.model, way.nodes-is)
      | inr way ↦ grind only (way.in-None.is, way.singleton_seq-nodes.ensures.model, way.nodes-is)
    ]) (known.room_for.result,
        grind only (known.room_for.ensures.model, known.end-state, known.len.ensures.value, known.len-2.ensures.value),
        """
    paths(target, "parser/string", "template_part_items", header, "TemplatePart", "Part", "template_part_model",
          ("-in_err-room_for",), args,
          witnesses=("template_list.result", "template_list.ensures.model", "match-template_list.nodes"),
          evidence={
              "-in_err-room_for": common + "grind default_tactic)",
              "": common + """grind only (known.in_ok-room_for.is, known.nodes_items.ensures.model,
            known.deref.ensures.value, known.end-state))""",
          })


def collect_parts(target):
    module = "Rattle.seedbed_python.specs.CollectParts"
    inv = target / "proofs/Invariants.antt"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = f"use {module} as collectparts\n"
    text = link.replace_once(lib.read_text(), needs, use + needs)
    invariants = use + inv.read_text()
    template = "fn template_items(state: &mut Parser, parts: &[NodeId]) -> Result<Vec<Item>, ParseError>"
    flatten = """fn flatten_parts(
    source: &[u8],
    state: &mut Parser,
    parts: &[NodeId],
) -> Result<Vec<Item>, ParseError>"""
    joined = """fn joined_values(
    source: &[u8],
    state: &mut Parser,
    nodes: &[NodeId],
    raw: bool,
) -> Result<Vec<NodeId>, ParseError>"""
    for name, header, child, model in (
        ("template_items", template, "template_part_items", "Templates"),
        ("flatten_parts", flatten, "part_items", "Flat"),
        ("joined_values", joined, "node_values", "Joined"),
    ):
        values = name == "joined_values"
        sourced = name != "template_items"
        seq, acc = ("nodes", "values") if values else ("parts", "items")
        raw = " now.args.raw" if values else ""
        if values:
            track = "TrackValues now.args.source.now"
            program = "collectparts.nodes (collectparts.joined src known.args.raw)"
        elif sourced:
            track = "TrackFlat now.args.source.now"
            program = "collectparts.items (collectparts.flat src)"
        else:
            track = "Track collectparts.items collectparts.template"
            program = "collectparts.items collectparts.template"
        old = f"""parser-string-{name} = record {{
  loop-index = λ now. Preserves now.args.state.old now.state.old;"""
        new = old[:-1] + f""" ×
      collectparts.{track} now.args.state.old now.args.{seq}.now{raw} now.state.old now.{acc} now.index;"""
        invariants = link.replace_once(invariants, old, new)
        args = ("state.old", "nodes.now", "raw", "state.new") if values else ("state.old", "parts.now", "state.new")
        if sourced:
            args = ("source.now", *args)
        ensure_model(target, "parser/string", header, "CollectParts", model, args)
        binder = "λ src input. " if sourced else ""
        start = f"{program} known.args.state.old known.args.{seq}.now"
        invariant = "(known.loop-index.invariant.1 src input)" if sourced else "known.loop-index.invariant.1"
        current = f"known.loop-index.state known.loop-index.{acc} known.loop-index.index {invariant}"
        entry = f"known.{child}-{acc}.ensures.model"
        if sourced:
            entry = f"(λ s v x. {entry} src s v x input)"
        part = f"""{current} known.element-{seq}.value
    known.borrow-{child}.new known.{child}-{acc}.result
    (grind default_tactic) known.element-{seq}.is {entry}"""
        for ending, proof in (
            ("loop-index-init", f"""(grind default_tactic,
    {binder}grind only (known.new-{acc}.ensures.value, collectparts.begin_parts {start}))"""),
            ("loop-index-preserved", f"""(grind only (known.loop-index.invariant.0, known.{child}-{acc}.ensures.frame),
    {binder}collectparts.keep_part {start} {part}
    known.in_ok-{acc}.field-0 known.index.result known.in_ok-{acc}.is (grind default_tactic))"""),
            (f"returns-in_err-{acc}-clause-model", f"""{binder}collectparts.fail_part {start} known.args.state.new _
    {part} known.in_err-{acc}.field-0 known.in_err-{acc}.is refl known.end-state"""),
            ("returns-clause-model", f"""{binder}collectparts.end_parts {start} known.args.state.new _
    {current} (grind default_tactic) refl known.end-state"""),
        ):
            goal = f"parser-string-{name}-{ending}"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    inv.write_text(invariants)
    lib.write_text(text)


def join_calls(collect, *, bundled=False):
    cases = {}
    prefix = ""
    for index, (fn, name) in enumerate(((collect, "items"), ("fold_items", "values"), ("add_list", "list"))):
        child = f"known.{fn}-{name}"
        sep = ", " if index or bundled else " "
        deref = ("", "known.deref.ensures.value, ", "known.deref-2.ensures.value, ")[index]
        for status, tag in (("err", "Err"), ("ok", "Ok")):
            field = f"known.in_{status}-{name}"
            args = (f"known.borrow-{fn}.new", f"({tag} {field}.field-0)",
                    f"(grind only ({deref}{field}.is, {child}.ensures.model))")
            call = prefix + sep.join(args) + sep
            if status == "err":
                cases[f"-in_err-{name}"] = call + "(refl, known.end-state)" + ")" * index
            else:
                prefix = call + ("(" if index < 2 else "")
    cases[""] = prefix + "known.finish.ensures.model))"
    return cases


def template_join(target):
    header = """fn concatenate_tstrings(
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId>"""
    cases = join_calls("template_items")
    paths(target, "parser/string", "concatenate_tstrings", header, "ItemJoin", "Join", "template_join_model",
          tuple(branch for branch in cases if branch), ("state.old", "state.new", "parts.now", "pos", "end"),
          evidence=cases)


def continuation_width(target):
    header = "fn continuation_width(source: &[u8], index: usize, end: usize) -> usize"
    room = "(grind only (known.ranges.source-length, known.wide_words.address_space))"
    early = """(elim known.after-if-source-ne92-2.branch [
      | inl way ↦ inl (grind default_tactic)
      | inr way ↦ inr (grind default_tactic, inl (grind default_tactic))
    ])"""
    next_byte = """(inr (grind default_tactic, inr (grind default_tactic,
        known.element-source-2.value, grind default_tactic, """
    last = """inr (grind default_tactic, inr (grind default_tactic, elim known.after-if-add-end.branch [
      | inl found ↦ inr (grind default_tactic, found.element-source-3.value, grind default_tactic, grind default_tactic)
      | inr rest ↦ elim rest.not-then-add-end-2.branch [
          | inl short ↦ inl (grind default_tactic)
          | inr other ↦ inr (grind default_tactic, other.element-source-3.value, grind default_tactic, grind default_tactic)
        ]
    ]))"""
    cases = {
        "-then-add-end": early,
        "-then-next-eq10": next_byte + "inl (grind default_tactic))))",
        "-then-next-ne13": next_byte + "inr (grind default_tactic, inl (grind default_tactic)))))",
        "": next_byte + last + ")))",
    }
    paths(target, "parser/string", "continuation_width", header, "ContinuationWidth", "Width", "continuation_width_model",
          tuple(branch for branch in cases if branch), ("source.now", "index", "end"),
          witnesses=("requires", "element-source.value", "element-source.is"),
          evidence={branch: f"{room} {proof}" for branch, proof in cases.items()})


def text_is_empty(target):
    module = "Rattle.seedbed_python.specs.EmptyText"
    inv = target / "proofs/Invariants.antt"
    old = """parser-string-text_is_empty = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-string-text_is_empty = record {
  loop-index = λ now. TrackText now.args.source.now now.args.range now.args.raw now.index;"""
    inv.write_text(f"from {module} use Track as TrackText\n" + link.replace_once(inv.read_text(), old, new))
    header = "fn text_is_empty(source: &[u8], range: TextRange, raw: bool) -> bool"
    args = ("source.now", "range", "raw")
    run = "(inr (inr (known.loop-index.index, known.loop-index.invariant, "
    paths(target, "parser/string", "text_is_empty", header, "EmptyText", "Empty", "text_empty_model",
          ("-then-end-len", "-then-raw", "-then-width-eq0"), args, evidence={
              "-then-end-len": "(inl (grind default_tactic))",
              "-then-raw": "(inr (inl (grind default_tactic)))",
              "-then-width-eq0": run + """inr (grind default_tactic,
        grind only (known.continuation_width-width.ensures.model, known.if-width-eq0.is), refl))))""",
              "": run + "inl (grind default_tactic))))",
          })
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"use {module} as emptytext\n{needs}")
    start = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"emptytext.begin_text {start} (grind default_tactic) (grind default_tactic)"),
        ("preserved", f"""emptytext.keep_text {start}
    known.loop-index.index known.index.result known.loop-index.invariant (grind default_tactic)
    known.continuation_width-width.result known.continuation_width-width.ensures.model known.if-width-eq0.is
    (grind only (known.add-index.passed, known.wide_words.address_space)) (grind default_tactic)"""),
    ):
        goal = f"parser-string-text_is_empty-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def content_range(target):
    header = "fn content_range(source: &[u8], range: TextRange) -> TextRange"
    room = "(grind only (known.ranges.source-length, known.wide_words.address_space))"
    early = """(elim known.after-if-end-len-2.branch [
      | inl way ↦ inl (grind default_tactic)
      | inr way ↦ inr (grind default_tactic, inl (grind default_tactic))
    ])"""
    opening = """(inr (grind default_tactic, inr (grind default_tactic,
        known.element-source.value, known.element-source.is, known.after-if-room-ge6.triple,
        grind default_tactic, """
    cases = {
        "-then-open-end": early,
        "-then-room-mul": opening + "inl (grind default_tactic))))",
        "": opening + "inr (grind default_tactic))))",
    }
    paths(target, "parser/string", "content_range", header, "ContentRange", "Content", "content_range_model",
          tuple(branch for branch in cases if branch), ("source.now", "range"),
          witnesses=("prefix_end-open.result", "prefix_end-open.ensures.model"),
          evidence={branch: f"{room} {proof}" for branch, proof in cases.items()})


def part_items(target):
    header = "fn plain_is_empty(source: &[u8], range: TextRange) -> bool"
    paths(target, "parser/string", "plain_is_empty", header, "PartItems", "Plain", "plain_empty_model",
          (), ("source.now", "range"),
          witnesses=("prefix_has-raw.result", "prefix_has-raw.ensures.model",
                     "content_range.result", "content_range.ensures.model"),
          evidence="known.text_is_empty.ensures.model")
    header = """fn part_items(
    source: &[u8],
    state: &mut Parser,
    items: Vec<Item>,
    part: NodeId,
) -> Result<Vec<Item>, ParseError>"""
    args = ("source.now", "state.old", "state.new", "items", "part")
    size = "(grind only (known.ranges.items-facts.0, known.wide_words.address_space))"

    def branch(kind, suffix, success):
        name = "way" if success else "known"
        tag = f"-in-{kind}" if suffix else ""
        shape = f"batch_types.parser-action-Shape.{kind}"
        prefix = ""
        if kind == "Constant":
            shape = f"({shape} {name}.in-Constant.field-0 {name}.in-Constant.field-1)"
            effect = """(way.plain_is_empty-empty.result, way.plain_is_empty-empty.ensures.model,
            grind only (way.push.ensures.value, way.value-is))"""
        elif kind == "Joined":
            shape = f"({shape} {name}.in-Joined.field-0)"
            prefix = f"{name}.list_items-nodes.result, {name}.list_items-nodes.ensures.model, "
            effect = """(way.nodes_items.result,
            grind only (way.nodes_items.ensures.model, way.deref.ensures.value, way.end-state), way.value-is)"""
        else:
            effect = """(way.node_item.result, grind only (way.node_item.ensures.model, way.end-state),
            grind only (way.push-in-Other.ensures.value, way.value-is))"""
        if success:
            out = f"Ok way.in_ok-room_for{suffix}.field-0"
        else:
            out = f"Err known.in_err-room_for{suffix}.field-0"
            effect = "(refl, refl)"
        facts = f"{name}.room_for{tag}.ensures.model, {name}.len{tag}.ensures.value"
        if tag:
            facts += f", {name}.end-state"
        if kind == "Joined":
            facts += f", {name}.len{tag}-2.ensures.value"
        status = "ok" if success else "err"
        facts += f", {name}.in_{status}-room_for{suffix}.is"
        space = f"({out}, grind only ({facts}), {effect})"
        result = f"({prefix}{space})" if prefix else space
        return f"({shape}, {name}.in-{kind}.is, {result})"

    branches = {f"-in_err-room_for{suffix}": f"{size} {branch(kind, suffix, False)}"
                for kind, suffix in (("Constant", ""), ("Joined", "-2"), ("Other", "-3"))}
    branches[""] = f"""{size} (elim known.match-shape_of.branch [
      | inl way ↦ {branch("Constant", "", True)}
      | inr rest ↦ elim rest [
          | inl way ↦ {branch("Joined", "-2", True)}
          | inr way ↦ {branch("Other", "-3", True)}
        ]
    ])"""
    paths(target, "parser/string", "part_items", header, "PartItems", "Part", "part_items_model",
          tuple(branch for branch in branches if branch), args,
          witnesses=("shape_of.result", "shape_of.ensures.model"), evidence=branches)


def string_edges(target):
    for edge in ("start", "end"):
        name = f"is_string_{edge}"
        paths(target, "parser/string", name, f"fn {name}(kind: TokenKind) -> bool",
              "StringEdges", edge.title(), f"string_{edge}_model", (), ("kind",))


def openers(target):
    module = "Rattle.seedbed_python.specs.Openers"
    inv = target / "proofs/Invariants.antt"
    text = link.replace_once(inv.read_text(), "now.i ≤ length now.tokens.now;",
                             """now.i ≤ length now.tokens.now ×
      WalkWide now.tokens.now now.args.pos now.i;""")
    walk = "context.Walk now.tokens.now now.i now.top now.openers"
    text = link.replace_once(text, walk + ";", walk + " ×\n      WalkOpeners now.tokens.now now.i now.top now.openers;")
    inv.write_text(f"from {module} use WalkWide, Walk as WalkOpeners\n" + text)
    xs = "known.args.tokens.now"
    track = "known.loop-i.i known.loop-i.invariant.1"
    read = "(grind default_tactic, known.element-tokens.is)"
    seen = f"(grind default_tactic, known.i.is, {read})"
    scanned = "(inr (known.loop-i.i, known.loop-i.invariant.1, "
    found = scanned + f"inr (known.i.result, known.element-tokens.value, {seen},\n        "
    exits = {
        "-then-pos-len": "(inl (grind default_tactic, refl))",
        "-then-is_string_start": found + "inl (grind default_tactic, refl))))",
        "-then-is_string_end": found + "inr (grind default_tactic, grind default_tactic, refl))))",
        "": scanned + "inl (grind default_tactic, refl)))",
    }
    paths(target, "parser/string", "has_wide_format", "fn has_wide_format(tokens: &[Token], pos: usize) -> bool",
          "Openers", "Wide", "wide_model", tuple(branch for branch in exits if branch), ("tokens.now", "pos"),
          evidence=exits)
    paths(target, "parser/string", "string_openers", "fn string_openers(tokens: &[Token]) -> Vec<usize>",
          "Openers", "Openers", "openers_model", (), witnesses=("loop-i.i", "loop-i.top", "loop-i.invariant.4"))
    paths(target, "parser/string", "prepare_format", "fn prepare_format(state: &mut Parser, pos: usize)",
          "Openers", "Prepared", "prepare_model", (), ("state.old", "pos", "state.new"), unit=True,
          evidence="""(elim known.after-if-is_empty.branch [
      | inl wide ↦ inr (grind default_tactic, inr (grind default_tactic, grind default_tactic, grind default_tactic))
      | inr skip ↦ elim skip.not-then-is_empty.branch [
          | inl existing ↦ inl (grind default_tactic, grind default_tactic)
          | inr small ↦ inr (grind default_tactic, inl (grind default_tactic, grind default_tactic)) ]
    ])""")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs,
                             f"from {module} use begin_wide, more_wide, begin_openers, more_openers\n" + needs)
    for role, proof in (
        ("has_wide_format-loop-i-init", f"""(grind default_tactic,
    begin_wide {xs} known.args.pos (grind default_tactic) (grind default_tactic))"""),
        ("has_wide_format-loop-i-preserved", f"""(grind default_tactic,
    more_wide {xs} known.args.pos {track} known.i.result known.element-tokens.value
        {seen} (grind default_tactic) (grind default_tactic))"""),
    ):
        goal = f"parser-string-{role}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} known = {proof}\n"
    for ending, proof in (
        ("init", f"begin_openers {xs} _ (grind default_tactic)"),
        ("preserved", f"""more_openers {xs} known.loop-i.i known.loop-i.top known.loop-i.openers known.loop-i.invariant.4
        known.i.result known.if-is_string_start.top known.borrow-push.new known.element-tokens.value {read}
        known.loop-i.invariant.0 (grind only (known.ranges.tokens-length, known.wide_words.address_space))
        grew known.i.is (elim known.if-is_string_start.branch [
          | inl way ↦ inl (grind default_tactic)
          | inr way ↦ inr (grind default_tactic, way.is_string_end.result, way.is_string_end.ensures.model,
              grind with_elements, grind default_tactic) ])"""),
    ):
        goal = f"parser-string-string_openers-loop-i-{ending} known =\n"
        body = text.split(goal, 1)[1].split("\n\n", 1)[0]
        if not body.endswith(")"):
            raise SystemExit(f"expected a tuple for {goal}")
        text = link.replace_once(text, goal + body, goal + body[:-1] + f",\n      {proof})")
    lib.write_text(text)


def enclosing_raw(target):
    module = "Rattle.seedbed_python.specs.EnclosingRaw"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-enclosing_raw = record {
  loop-index = λ now. now.depth + now.index ≤ now.args.pos;"""
    new = old[:-1] + """ ×
      RawTrack now.args.source.now now.args.state.now now.args.pos now.index now.depth;"""
    file.write_text(f"from {module} use Track as RawTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "state.now", "pos")
    header = "fn enclosing_raw(source: &[u8], state: &Parser, pos: usize) -> bool"
    track = ("loop-index.index", "loop-index.depth", "loop-index.invariant.1")
    found = """(inr (known.index.result, known.element-value.value, grind default_tactic,
        grind default_tactic, grind default_tactic, known.if-depth-eq0.is,
        grind only (known.prefix_has.ensures.model, known.element-value.is, known.element-value-2.is,
                    known.deref.ensures.value, known.deref-then-depth-eq0.ensures.value)))"""
    paths(target, "parser/string", "enclosing_raw", header, "EnclosingRaw", "Raw", "enclosing_model",
          ("-then-depth-eq0",), args, witnesses=track,
          evidence={"-then-depth-eq0": found, "": "(inl (grind default_tactic, refl))"})
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_raw, keep_raw\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    current = " ".join(f"known.{arg}" for arg in track)
    step = """(elim known.if-is_string_end.branch [
      | inl end ↦ inl (grind default_tactic, grind default_tactic)
      | inr rest ↦ inr (grind default_tactic, elim rest.if-is_string_start.branch [
          | inl start ↦ inl (grind default_tactic, grind default_tactic, grind default_tactic)
          | inr other ↦ inr (grind default_tactic, grind default_tactic)
        ])
    ])"""
    for ending, proof in (
        ("init", f"(grind default_tactic, begin_raw {inputs})"),
        ("preserved", f"""(grind default_tactic, keep_raw {inputs} {current}
    known.index.result known.if-is_string_end.depth known.element-value.value (grind default_tactic)
    (grind only (known.ranges.pos, known.wide_words.address_space, known.loop-index.invariant.0,
                 known.if-index-gt0.is)) {step})"""),
    ):
        goal = f"parser-string-enclosing_raw-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def format_raw(target):
    header = "fn format_raw(source: &[u8], state: &Parser, pos: usize) -> bool"
    read = """(inr (known.element-value.value, grind default_tactic,
        grind only (known.element-value.is, known.deref.ensures.value), """
    hit = read + """inr (known.element-value-2.value, (grind default_tactic, grind default_tactic),
        grind only (known.element-value-2.is, known.deref-then-top-len.ensures.value),
        known.prefix_has.ensures.model)))"""
    miss = read + """inl (grind default_tactic, refl)))"""
    paths(target, "parser/string", "format_raw", header, "FormatRaw", "Raw", "format_model",
          ("-then-top-len", "-then-pos-len"), ("source.now", "state.now", "pos"),
          evidence={"-then-top-len": hit, "-then-pos-len": miss,
                    "": "(inl (grind default_tactic, known.enclosing_raw.ensures.model))"})


def escape_end(target):
    header = "fn escape_end(source: &[u8], index: usize, end: usize, raw: bool, named: bool) -> (usize, bool)"
    read = "(inr (grind default_tactic, known.element-source.value, grind default_tactic, "
    letter = read + "inr (grind default_tactic, "
    cases = {
        "-then-next-end": "(inl (grind default_tactic))",
        "-then-escaped-eq125": read + "inl (grind default_tactic)))",
        "-then-source-eq123": letter + "inl (grind default_tactic))))",
        "": letter + "inr (grind default_tactic))))",
    }
    paths(target, "parser/string", "escape_end", header, "EscapeEnd", "Escape", "escape_end_model",
          tuple(branch for branch in cases if branch), ("source.now", "index", "end", "raw", "named"),
          witnesses=("requires",), evidence=cases)


def pair_step(target):
    header = "fn pair_step(source: &[u8], end: usize, raw: bool, scan: PairScan) -> PairScan"
    brace = "grind only (known.is_brace.ensures.model, known.if-is_brace.is)"
    other = f"(inr (grind default_tactic, inr ({brace}, "
    cases = {
        "-then-closes_name": "(inl (grind default_tactic))",
        "-then-is_brace": f"""(inr (grind default_tactic, inl ({brace}, elim known.if-sub-ge2.branch [
          | inl full ↦ inl (grind default_tactic)
          | inr short ↦ inr (grind default_tactic)
        ])))""",
        "-then-byte-eq92": other + """inl (grind default_tactic, known.escape_end-next.result,
        known.escape_end-next.ensures.model, grind default_tactic))))""",
        "": other + "inr (grind default_tactic))))",
    }
    paths(target, "parser/string", "pair_step", header, "PairScan", "Step", "pair_step_model",
          tuple(branch for branch in cases if branch), ("source.now", "end", "raw", "scan"),
          witnesses=("requires", "element-source.value", "element-source.is"), evidence=cases)


def string_trim(target):
    module = "Rattle.seedbed_python.specs.StringTrim"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-last_pair_end = record {
  loop-scan = λ _. Unit {0};"""
    new = """parser-string-last_pair_end = record {
  loop-scan = λ now. LastTrack now.args.source.now now.args.range now.args.raw now.scan;"""
    file.write_text(f"from {module} use Track as LastTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "range", "raw")
    header = "fn last_pair_end(source: &[u8], range: TextRange, raw: bool) -> usize"
    paths(target, "parser/string", "last_pair_end", header, "StringTrim", "Last", "last_pair_model", (), args,
          witnesses=("loop-scan.scan", "loop-scan.invariant"), evidence="(grind default_tactic) refl")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_last, keep_last\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"begin_last {inputs}"),
        ("preserved", f"""keep_last {inputs} known.loop-scan.scan known.pair_step-scan.result
    known.loop-scan.invariant (grind default_tactic) known.pair_step-scan.ensures.model"""),
    ):
        goal = f"parser-string-last_pair_end-loop-scan-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
    header = "fn trimmed_range(source: &[u8], range: TextRange, raw: bool) -> TextRange"
    middle = """inr (grind default_tactic, inr (grind default_tactic, mid.text_is_empty.result,
        mid.text_is_empty.ensures.model, (grind default_tactic, grind default_tactic)))"""
    trim = f"""(elim known.after-if-last-start.branch [
      | inl mid ↦ {middle}
      | inr rest ↦ elim rest.not-then-last-start.branch [
          | inl early ↦ inl (grind default_tactic)
          | inr later ↦ elim later [
              | inl late ↦ inr (grind default_tactic, inl (grind default_tactic))
              | inr mid ↦ {middle}
            ]
        ]
    ])"""
    paths(target, "parser/string", "trimmed_range", header, "StringTrim", "Trim", "trim_model", (), args,
          witnesses=("last_pair_end-last.result", "last_pair_end-last.ensures.model"), evidence=trim)
    header = "fn trimmed_literal(source: &[u8], literal: Literal, raw: bool) -> Option<Literal>"
    paths(target, "parser/string", "trimmed_literal", header, "StringTrim", "Changed", "changed_model",
          (), ("source.now", "literal", "raw"),
          witnesses=("trimmed_range-range.result", "trimmed_range-range.ensures.model"),
          evidence="(grind default_tactic) (grind default_tactic)")


def piece_count(target):
    header = "fn pieces_added(total: usize, extra: usize) -> usize"
    paths(target, "parser/string", "pieces_added", header, "PieceCount", "Added", "pieces_added_model",
          ("-then-extra-ge2",), ("total", "extra"))
    module = "Rattle.seedbed_python.specs.PieceCount"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-piece_count = record {
  loop-scan = λ _. Unit {0};"""
    new = """parser-string-piece_count = record {
  loop-scan = λ now. CountTrack now.args.source.now now.args.range now.args.raw now.scan now.start now.count;"""
    file.write_text(f"from {module} use Track as CountTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "range", "raw")
    track = ("loop-scan.scan", "loop-scan.start", "loop-scan.count", "loop-scan.invariant")
    header = "fn piece_count(source: &[u8], range: TextRange, raw: bool) -> usize"
    last = """(grind default_tactic) (elim known.after-if-start-end.branch [
      | inl full ↦ inr (grind default_tactic, inr (grind default_tactic, grind default_tactic))
      | inr rest ↦ elim rest.not-then-start-end.branch [
          | inl idle ↦ inl (grind default_tactic)
          | inr empty ↦ inr (grind default_tactic, inl (grind default_tactic, grind default_tactic))
        ]
    ])"""
    paths(target, "parser/string", "piece_count", header, "PieceCount", "Counted", "piece_count_model",
          (), args, witnesses=track, evidence=last)
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_count, count_step\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    current = " ".join(f"known.{arg}" for arg in track)
    step = """(elim known.if-last-start.branch [
      | inl piece ↦ inr (grind default_tactic, elim piece.if-not-text_is_empty.branch [
          | inl full ↦ inr (grind default_tactic, grind default_tactic)
          | inr empty ↦ inl (grind default_tactic, grind default_tactic)
        ])
      | inr idle ↦ inl (grind default_tactic)
    ])"""
    for ending, proof in (
        ("init", f"begin_count {inputs}"),
        ("preserved", f"""count_step {inputs} {current}
    known.pair_step-scan.result known.if-last-start.start known.if-last-start.count
    (grind default_tactic) known.pair_step-scan.ensures.model {step}
    (grind default_tactic) (grind default_tactic)"""),
    ):
        goal = f"parser-string-piece_count-loop-scan-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def text_pieces(target):
    module = "Rattle.seedbed_python.specs.TextPieces"
    file = target / "proofs/Invariants.antt"
    old = """parser-string-text_pieces = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-string-text_pieces = record {
  loop-index = λ now. PiecesTrack now.args.source.now now.args.state.now now.args.nodes.now now.args.raw
      now.index now.total;"""
    file.write_text(f"from {module} use Track as PiecesTrack\n" + link.replace_once(file.read_text(), old, new))
    args = ("source.now", "state.now", "nodes.now", "raw")
    track = ("loop-index.index", "loop-index.total", "loop-index.invariant")
    read = """(grind default_tactic, known.element-nodes.value, known.element-nodes.is,
        known.shape_of.result, known.shape_of.ensures.model, """
    stop = read + """elim known.in-Joined.is [
          | inl joined ↦ grind default_tactic
          | inr other ↦ grind default_tactic
        ])"""
    header = "fn text_pieces(source: &[u8], state: &Parser, nodes: &[NodeId], raw: bool) -> usize"
    paths(target, "parser/string", "text_pieces", header, "TextPieces", "Total", "text_pieces_model",
          ("-in-Joined",), args, witnesses=track,
          evidence={"-in-Joined": f"(inr ({stop}, refl))", "": "(inl (grind default_tactic, refl))"})
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_pieces, keep_pieces\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    current = " ".join(f"known.{arg}" for arg in track)
    for ending, proof in (
        ("init", f"begin_pieces {inputs}"),
        ("preserved", f"""keep_pieces {inputs} {current}
    known.index.result known.pieces_added-total.result known.in-Constant.field-0.range {read}grind default_tactic)
    known.piece_count.result known.piece_count.ensures.model known.pieces_added-total.ensures.model
    (grind default_tactic)"""),
    ):
        goal = f"parser-string-text_pieces-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def node_values(target):
    header = """fn node_values(
    source: &[u8],
    state: &mut Parser,
    values: Vec<NodeId>,
    node: NodeId,
    raw: bool,
) -> Result<Vec<NodeId>, ParseError>"""
    args = ("source.now", "state.old", "state.new", "values", "node", "raw")
    room = "(grind only (known.ranges.values-facts.0, known.wide_words.address_space))"

    def shape(kind, who):
        tag = f"batch_types.parser-action-Shape.{kind}"
        if kind == "Constant":
            tag = f"({tag} {who}.in-Constant.field-0 {who}.in-Constant.field-1)"
        if kind == "Joined":
            tag = f"({tag} {who}.in-Joined.field-0)"
        return f"{tag}, {who}.in-{kind}.is"

    def branch(kind, result, who="known"):
        suffix = {"Constant": "", "Joined": "-2", "Other": "-3"}[kind]
        mid = f"{who}.borrow-room_for.new" if kind == "Constant" else "known.args.state.new"
        if result:
            out = f"Ok {who}.in_ok-room_for{suffix}.field-0"
        else:
            out = f"Err {who}.in_err-room_for{suffix}.field-0"
            result = "(refl, grind default_tactic)"
        space = f"({mid}, {out}, grind default_tactic, {result})"
        if kind == "Constant":
            space = f"inr (grind only ({who}.if-text_is_empty.is, {who}.text_is_empty.ensures.model), {space})"
        if kind == "Joined":
            space = f"({who}.list_items-more.result, {who}.list_items-more.ensures.model, {space})"
        return f"({shape(kind, who)}, {space})"

    empty = f"({shape('Constant', 'known')}, inl (grind default_tactic))"
    failed = """(Some known.in-Some.field-0, grind default_tactic,
        (Err known.in_err-add_literal.field-0,
         grind only (known.add_literal.ensures.model.0, known.in_err-add_literal.is), (refl, refl)))"""
    trimmed = """(elim way.match-trimmed_literal.branch [
          | inl added ↦ (Some added.in-Some.field-0,
              grind only (way.trimmed_literal.ensures.model, added.in-Some.is),
              (Ok added.in_ok-add_literal.field-0,
               grind only (added.add_literal.ensures.model.0, added.in_ok-add_literal.is),
               grind only (added.push.ensures.value, added.values-is, way.value-is)))
          | inr kept ↦ (None, grind only (way.trimmed_literal.ensures.model, kept.in-None.is),
              (kept.end-state, grind only (kept.push-in-None.ensures.value, kept.values-is, way.value-is)))
        ])"""
    joined = """(way.seq_extend.result, grind default_tactic, grind default_tactic, grind default_tactic)"""
    cases = {
        "-then-text_is_empty": empty,
        "-in_err-room_for": branch("Constant", None),
        "-in_err-add_literal": branch("Constant", failed),
        "-in_err-room_for-2": branch("Joined", None),
        "-in_err-room_for-3": branch("Other", None),
        "": f"""(elim known.match-shape_of.branch [
      | inl way ↦ {branch("Constant", trimmed, "way")}
      | inr rest ↦ elim rest [
          | inl way ↦ {branch("Joined", joined, "way")}
          | inr way ↦ {branch("Other", "(grind default_tactic)", "way")}
        ]
    ])""",
    }
    paths(target, "parser/string", "node_values", header, "NodeValues", "Node", "node_values_model",
          tuple(branch for branch in cases if branch), args,
          witnesses=("shape_of.result", "shape_of.ensures.model"),
          evidence={branch: f"{room} {proof}" for branch, proof in cases.items()})


def string_display(target):
    seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
    close = "grind only (known.at-2.ensures.value, known.if-not-at-2.is)"
    for name, child, model, proof in (
        ("parse_fstring", "repeat_fstring_middle", "Formatted", "formatted_model"),
        ("tstring_raw", "repeat_tstring_middle", "RawTemplate", "raw_template_model"),
    ):
        cases = {"-then-not-at": f"(λ _. inr ({seen}, known.no_match.ensures.value, known.end-state))"}
        prefix = f"""(λ ready. inl ({seen}, (known.borrow-{child}.new, """
        for status, tag in (("err", "Err"), ("ok", "Ok")):
            field = f"known.in_{status}-sequence"
            call = prefix + f"""({tag} {field}.field-0),
            grind only (known.new.ensures.value, {field}.is, known.{child}-sequence.ensures.model level (ready ({seen}))), """
            if status == "err":
                cases["-in_err-sequence"] = call + "(refl, known.end-state))))"
        cases["-then-not-at-2"] = call + f"inr ({close}, known.no_match-then-not-at.ensures.value, known.end-state))))"
        prefix = call + f"""inl ({close}, (known.element-value.value,
            grind only (known.deref.ensures.value, known.element-value.is), known.prefix_has-raw.result,
            known.prefix_has-raw.ensures.model, """
        for index, (fn, var) in enumerate((("joined_values", "values"), ("add_list", "list")), 2):
            for status, tag in (("err", "Err"), ("ok", "Ok")):
                field = f"known.in_{status}-{var}"
                call = prefix + f"""known.borrow-{fn}.new, ({tag} {field}.field-0),
            grind only (known.deref-{index}.ensures.value, {field}.is, known.{fn}-{var}.ensures.model), """
                if status == "err":
                    cases[f"-in_err-{var}"] = call + "(refl, known.end-state)" + ")" * (index + 3)
            prefix = call + "("
        cases[""] = call + "known.finish.ensures.model))))))"
        if name == "parse_fstring":
            cases = native_choices.descending(cases)
        paths(target, "parser/string", name, pattern_signature(name), "StringDisplay", model, proof,
              tuple(key for key in cases if key), MEMO_ARGS[:-1], recursive=True, evidence=cases,
              domain=piece_domain("f" if name == "parse_fstring" else "t", middle=True))
    paths(target, "parser/string", "parse_tstring", pattern_signature("parse_tstring"), "StringDisplay",
          "Template", "template_display_model", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True,
          evidence=depth_evidence("tstring_raw", "known.tstring_raw.ensures.model level"),
          domain=piece_domain("t", middle=True))


def full_format(target):
    seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
    for kind, child, model in (
        ("f", "repeat_format_spec", "Formatted"),
        ("t", "repeat_tstring_format_spec", "Template"),
    ):
        def sequence(status, tag, tail):
            field = f"known.in_{status}-sequence"
            return f"""(λ ready. inl ({seen}, (known.borrow-{child}.new, ({tag} {field}.field-0),
            grind only (known.new.ensures.value, {field}.is, known.{child}-sequence.ensures.model level (ready ({seen}))),
            {tail})))"""

        def finish(branch):
            return sequence("ok", "Ok", f"""(known.borrow-prepare_format.new, known.prepare_format.ensures.model,
            (known.format_raw-raw.result, known.format_raw-raw.ensures.model,
            known.text_pieces.result, grind only (known.deref.ensures.value, known.text_pieces.ensures.model),
            {branch}))""")

        test = "grind only (known.if-text_pieces-ge2.is)"
        literal = finish(f"""inl ({test}, (known.node_range-range.result, known.node_range-range.ensures.model,
            known.add_literal-node.result, known.add_literal-node.ensures.model.0, grind default_tactic))""")
        cases = {
            "-then-not-at": f"(λ _. inr ({seen}, known.no_match.ensures.value, known.end-state))",
            "-in_err-sequence": sequence("err", "Err", "(refl, known.end-state)"),
            "-in_err-node": literal,
            "-then-text_pieces-ge2": literal,
        }

        def call(index, fn, var, tail=None):
            status, tag = ("err", "Err") if tail is None else ("ok", "Ok")
            field = f"known.in_{status}-{var}"
            return f"""known.borrow-{fn}.new, ({tag} {field}.field-0),
            grind only (known.deref-{index}.ensures.value, {field}.is, known.{fn}-{var}.ensures.model),
            {tail or "(refl, known.end-state)"}"""

        def join(fold=None):
            items = None if fold is None else f"""(known.nodes_items-items.result, grind only (known.new-2.ensures.value,
            known.deref-3.ensures.value, known.nodes_items-items.ensures.model), ({fold}))"""
            return finish(f"inr ({test}, {call(2, 'joined_values', 'nodes', items)})")

        cases["-in_err-nodes"] = join()
        cases["-in_err-values"] = join(call(4, "fold_items", "values"))
        for key, end in (("-in_err-list", None), ("", "known.finish.ensures.model")):
            store = call(5, "add_list", "list", end)
            cases[key] = join(call(4, "fold_items", "values", f"({store})"))
        cases = native_choices.descending(cases)
        name = f"parse_{kind}string_full_format_spec"
        paths(target, "parser/string", name, pattern_signature(name), "FullFormat", model, f"full_{kind}_model",
              tuple(key for key in cases if key), MEMO_ARGS[:-1], recursive=True, evidence=cases,
              domain=piece_domain(kind))


def field_info(target):
    header = "fn conversion_at(source: &[u8], start: usize) -> u32"
    letter = """(elim known.if-start-len.branch [
        | inl hit ↦ inl (grind default_tactic, hit.conversion_letter.result,
            hit.conversion_letter.ensures.model, grind default_tactic)
        | inr miss ↦ inr (grind default_tactic)
    ])"""
    paths(target, "parser/string", "conversion_at", header, "FieldInfo", "First", "conversion_at_model",
          (), ("source.now", "start"), evidence=letter)
    header = "fn after(source: &[u8], index: usize) -> usize"
    paths(target, "parser/string", "after", header, "FieldInfo", "After", "after_byte_model",
          (), ("source.now", "index"))
    header = "fn conversion_code(source: &[u8], state: &Parser, field: &Field) -> u32"
    conversion = """((λ name eq. elim known.match-conversion.branch [
        | inl way ↦ (way.node_start.result, grind default_tactic, grind default_tactic)
        | inr way ↦ absurd (grind default_tactic)
    ]), grind default_tactic, grind default_tactic)"""
    paths(target, "parser/string", "conversion_code", header, "FieldInfo", "Code", "conversion_code_model",
          (), ("source.now", "state.now", "field.now"), evidence=conversion)
    header = "fn debug_end(source: &[u8], state: &Parser, close: usize, field: &Field) -> usize"
    debug = """((λ name eq. elim known.match-conversion.branch [
        | inl way ↦ grind only (eq, way.in-Some.is, way.node_start.ensures.model, way.value-is)
        | inr way ↦ absurd (grind only (eq, way.in-None.is))
    ]), (λ format eq selected. elim known.match-conversion.branch [
        | inl way ↦ absurd (grind only (eq, way.in-Some.is))
        | inr way ↦ elim way.match-format.branch [
            | inl fmt ↦ (fmt.node_start-in-Some.result,
                grind only (selected, fmt.in-Some-format.is, fmt.node_start-in-Some.ensures.model),
                grind only (way.value-is, fmt.value-is, fmt.after.ensures.model))
            | inr missing ↦ absurd (grind only (selected, missing.in-None-format.is))
        ]
    ]), grind with_elements)"""
    paths(target, "parser/string", "debug_end", header, "FieldInfo", "End", "debug_end_model",
          (), ("source.now", "state.now", "close", "field.now"), evidence=debug)


def debug_evidence():
    def decorate(tail):
        return f"""(known.debug_end-stop.result, known.debug_end-stop.ensures.model, known.element-value.value,
        grind only (known.deref.ensures.value, known.element-value.is), known.after.result,
        known.after.ensures.model, known.borrow-add_literal.new, {tail})"""

    def literal(status, tag, tail):
        field = f"known.in_{status}-constant"
        return decorate(f"""({tag} {field}.field-0),
        grind default_tactic, {tail}""")

    def both(status, tag, tail):
        field = f"known.in_{status}-list"
        return literal("ok", "Ok", f"""(known.singleton_seq-rest.result, known.singleton_seq-rest.ensures.model,
        known.seq_insert_in_front-values.result, grind only (known.deref-2.ensures.value,
            known.seq_insert_in_front-values.ensures.model),
        (known.borrow-add_list.new, ({tag} {field}.field-0),
         grind only (known.deref-3.ensures.value, {field}.is, known.add_list-list.ensures.model), {tail}))""")

    error = "(refl, known.end-state)"
    joined = "(known.add_with_range-joined.result, known.add_with_range-joined.ensures.model.0, grind default_tactic)"
    return {
        "-in_err-constant": literal("err", "Err", error),
        "-in_err-list": both("err", "Err", error),
        "-in_err-joined": both("ok", "Ok", joined),
        "": both("ok", "Ok", joined),
    }


def debug_pair(target):
    header = """fn debug_pair(
    source: &[u8],
    state: &mut Parser,
    template: &Template,
    interpolation: NodeId,
) -> Step<NodeId>"""
    cases = {key: "(grind default_tactic) " + term for key, term in debug_evidence().items()}
    paths(target, "parser/string", "debug_pair", header, "DebugPair", "Pair", "debug_pair_model",
          tuple(key for key in cases if key), ("source.now", "state.old", "state.new", "template.now", "interpolation"),
          evidence=cases)


def build_fields(target):
    field = """fn build_field(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    close: usize,
    field: &Field,
) -> Step<NodeId>"""
    template = "fn build_interpolation(source: &[u8], state: &mut Parser, template: &Template) -> Step<NodeId>"
    for name, header, model, node, params, debug in (
        ("build_field", field, "Formatted", "formatted", ("pos", "close", "field.now"), debug_evidence()),
        ("build_interpolation", template, "Interpolation", "interpolation", ("template.now",),
         {"": "known.debug_pair.ensures.model"}),
    ):
        def create(status, tag, tail):
            value = f"known.in_{status}-{node}"
            return f"""(grind default_tactic, known.conversion_code-conversion.result,
        known.conversion_code-conversion.ensures.model, known.borrow-add_node.new, ({tag} {value}.field-0),
        grind only (known.end.is, {value}.is, known.add_node-{node}.ensures.model), {tail})"""

        cases = {
            f"-in_err-{node}": create("err", "Err", "(refl, known.end-state)"),
            "-then-not-debug": create("ok", "Ok", "inr (grind default_tactic)"),
        }
        for suffix, evidence in debug.items():
            cases[suffix] = create("ok", "Ok", f"inl (grind default_tactic, {evidence})")
        paths(target, "parser/string", name, header, "BuildField", model, name + "_model",
              tuple(k for k in cases if k), ("source.now", "state.old", "state.new", *params), evidence=cases)


def replacement_fields(target):
    def optional(name, n, params, cases, argument=""):
        start = f"""(known.borrow-{name}.new, known.{name}-found.result, known.{name}-found.ensures.model{argument}, """
        failed = f"known.in_err-found-{n}"
        result = {f"-in_err-found-{n}": start + f"inl ({failed}.field-0, {failed}.is, refl, known.end-state))"}
        ok = f"known.in_ok-found-{n}"
        pair = f"known.match-found-{n}"
        for suffix, term in cases.items():
            result[suffix] = start + f"""inr ({ok}.field-0, {ok}.is,
          ({pair}.value-field-0, {pair}.value-field-1,
           elim {pair}.branch [
             | inl way ↦ grind default_tactic
             | inr way ↦ grind default_tactic
           ], λ {params}. {term})))"""
        return result

    formatted = "grind only (pos, value, conv, fmt, known.build_field.ensures.model)"
    template = """(known.interpolation_text.result, grind only (pos, end, known.interpolation_text.ensures.model),
          grind only (pos, value, conv, fmt, known.build_interpolation.ensures.model))"""
    for kind, name, model, proof, finish in (
        ("f", "parse_fstring_replacement_field", "Formatted", "replacement_model", formatted),
        ("t", "parse_tstring_replacement_field", "Interpolation", "interpolation_field_model", template),
        ("t", "parse_tstring_format_spec_replacement_field", "Nested", "nested_format_model", formatted),
    ):
        closing = "grind only (known.at-2.ensures.value, known.if-not-at-2.is)"
        cases = {
            "-then-not-at-2": f"inr ({closing}, known.no_match-then-not-at.ensures.value, known.end-state)",
            "": f"inl ({closing}, {finish})",
        }
        spec = optional(f"parse_{kind}string_full_format_spec", 3, "z fmt", cases, " level")
        conversion = optional("parse_fstring_conversion", 2, "c conv", spec)
        debug = {suffix: f"""(λ x value e end. (known.at-debug.result, known.optional-after_equal.result,
          known.at-debug.ensures.model, known.optional-after_equal.ensures.model, {term}))"""
                 for suffix, term in conversion.items()}
        rhs = "(λ ready. known.parse_annotated_rhs-found.ensures.emission ready.0 ready.1)"
        entered = child_call("parse_annotated_rhs", debug, rhs)
        seen = "grind only (known.at.ensures.value, known.if-not-at.is)"
        paths_by_key = {key: f"(λ p pos. inl ({seen}, {term}))" for key, term in entered.items()}
        paths_by_key["-then-not-at"] = "(λ p pos. inr (grind default_tactic))"
        facts = native_choices.descending(paths_by_key)
        paths(target, "parser/string", name, pattern_signature(name), "Replacement", model, proof,
              tuple(key for key in facts if key), MEMO_ARGS[:-1], recursive=True, evidence=facts,
              domain=piece_domain(kind))


def string_node(target):
    build = """(grind default_tactic, λ _. inl (grind default_tactic, (known.element-value.value,
        grind only (known.element-value.is, known.deref.ensures.value),
        known.string_kind-kind.result, known.string_kind-kind.ensures.model,
        known.unicode_marker.result, known.unicode_marker.ensures.model,
        known.add_literal-node.result, known.add_literal-node.ensures.model.0, grind default_tactic)))"""
    paths(target, "parser/string", "parse_string", pattern_signature("parse_string"), "StringNode", "Parse",
          "string_model", ("-in_err-descend", "-then-not-at", "-in_err-node"),
          ("source.now", "state.old", "state.new", "pos", "budget"),
          evidence={"-in_err-descend": "(grind default_tactic)",
                    "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
                    "-in_err-node": build, "": build})


def pattern_signature(name):
    return f"""pub(super) fn {name}(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId>"""


def captures(target):
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    cases = """(grind default_tactic, λ _.
        (known.at_soft_keyword.result, known.at_soft_keyword.ensures.model, {}, grind default_tactic))"""
    build = cases.format("""(λ _. (known.store_name-name.result,
         grind default_tactic, known.store_name-name.ensures.model, grind default_tactic))""")
    skip = dict.fromkeys(("-then-not-at", "-then-followed_by_pattern_stop"), cases.format("grind default_tactic"))
    name = "parse_pattern_capture_target"
    paths(target, "parser/pattern", name, pattern_signature(name), "Capture", "Target", "capture_target",
          ("-in_err-descend", *skip, "-in_err-name"), args,
          evidence={"-in_err-descend": "(grind default_tactic)", **skip, "-in_err-name": build, "": build})
    name = "parse_double_star_pattern"
    paths(target, "parser/pattern", name, pattern_signature(name), "Capture", "Double", "double_star",
          ("-in_err-budget", "-then-not-at"), args,
          evidence={"-in_err-budget": "(grind default_tactic)",
                    "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
                    "": """(grind default_tactic, λ _. inl
        (grind default_tactic, (known.in_ok-budget.field-0, grind default_tactic,
         known.parse_pattern_capture_target.ensures.model)))"""})


def pattern_nodes(target):
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    named = "(known.node_range-name.result, known.node_range-name.ensures.model, known.finish.ensures.model)"
    for fn, model, proof, child, finish in (
        ("parse_capture_pattern", "Capture", "capture_node", "parse_pattern_capture_target", named),
        ("star_capture", "Star", "star_node", "parse_pattern_capture_target", f"(grind default_tactic, {named})"),
        ("star_wildcard", "Wild", "wild_node", "parse_wildcard_pattern", "known.finish.ensures.model"),
    ):
        if model == "Capture":
            signature = pattern_signature(fn)
            evidence = {"-in_err-budget": "(grind default_tactic)"}
            head = "(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, "
        else:
            signature = f"fn {fn}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
            evidence = {"-then-not-at": "(inr (grind default_tactic))"}
            head = "(inl (grind default_tactic, "
        call = head + f"""(known.borrow-{child}.new, known.{child}-found.result,
         known.{child}-found.ensures.model, """
        evidence.update({
            "-in_err-found": call + """inl (known.in_err-found.field-0, grind default_tactic,
         grind default_tactic, grind default_tactic))))""",
            "-else-found": call + "inr (inl (grind default_tactic, (grind default_tactic))))))",
            "": call + f"inr (inr (known.in-Some.field-0, grind default_tactic, {finish})))))",
        })
        paths(target, "parser/pattern", fn, signature, "PatternNodes", model, proof,
              tuple(key for key in evidence if key), args, evidence=evidence)


def choice_evidence(first, fallback, proof=None, *, occurrence=1):
    suffix = f"-{occurrence}" if occurrence > 1 else ""
    checked = proof or f"known.{first}-found{suffix}.ensures.model"
    head = f"""(known.borrow-{first}{suffix}.new, known.{first}-found{suffix}.result,
        {checked}, """
    return {
        "-in_err-found": head + """inl (known.in_err-found.field-0, grind default_tactic,
        grind default_tactic, grind default_tactic))""",
        "-in-Some": head + """inr (inl (known.in-Some.field-0, grind default_tactic,
        grind default_tactic, grind default_tactic)))""",
        "": head + f"inr (inr (grind default_tactic, {fallback})))",
    }


def depth_evidence(child, proof=None):
    checked = proof or f"known.{child}.ensures.model"
    return {
        "-in_err-budget": "(grind default_tactic)",
        "": f"""(grind default_tactic, λ _. (known.in_ok-budget.field-0,
        grind default_tactic, {checked}))""",
    }


def star_pattern(target):
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    for fn, model, proof, evidence in (
        ("star_pattern_raw", "Raw", "star_choice", choice_evidence("star_capture", "known.star_wildcard.ensures.model")),
        ("parse_star_pattern", "Star", "star_rule", depth_evidence("star_pattern_raw")),
    ):
        paths(target, "parser/pattern", fn, pattern_signature(fn), "Choices", model, proof,
              tuple(key for key in evidence if key), args, evidence=evidence)


def hit_outcomes(finish, repeat=False, *, hit=None):
    err = "in_err-found-2" if repeat else "in_err-found"
    if hit is None:
        hit = "in-Some-found" if repeat else "in-Some"
    success = finish if isinstance(finish, dict) else {"": finish}
    return {
        f"-{err}": f"inl (known.{err}.field-0, grind default_tactic, grind default_tactic, grind default_tactic)",
        "-else-found": "inr (inl (grind default_tactic, (grind default_tactic)))",
        **{suffix: f"inr (inr (known.{hit}.field-0, grind default_tactic, {term}))"
           for suffix, term in success.items()},
    }


def child_call(name, finish, proof=None, *, hit=None):
    checked = proof or f"known.{name}-found.ensures.model"
    return {suffix: f"""(known.borrow-{name}.new, known.{name}-found.result,
        {checked}, {outcome})""" for suffix, outcome in hit_outcomes(finish, hit=hit).items()}


def signed_numbers(target):
    args = ("source.now", "state.old", "state.new", "pos")
    paths(target, "parser/pattern", "negate",
          "fn negate(state: &mut Parser, pos: usize, operand: &Hit<NodeId>) -> Step<NodeId>",
          "SignedNumbers", "Negate", "negate_model", (), (*args[1:], "operand.now"),
          evidence="known.finish.ensures.model")
    finish = "known.negate.ensures.model"
    negated = {"-then-not-at": "(grind default_tactic)"}
    for suffix, outcome in hit_outcomes(finish).items():
        negated[suffix] = f"""((λ _. (known.borrow-add_number.new, known.add_number-found.result,
        (grind default_tactic, known.add_number-found.ensures.model), {outcome})), grind default_tactic)"""
    paths(target, "parser/pattern", "negated_number",
          "fn negated_number(source: &[u8], state: &mut Parser, pos: usize) -> Step<NodeId>",
          "SignedNumbers", "Negated", "negated_model", tuple(k for k in negated if k), args, evidence=negated)
    signed = {
        "-in_err-descend": "(grind default_tactic)",
        "-then-at": """(grind default_tactic, λ _. ((λ _. (grind default_tactic,
        known.add_number.ensures.model)), grind default_tactic))""",
        "": "(grind default_tactic, λ _. (grind default_tactic, λ _. known.negated_number.ensures.model))",
    }
    real = "parse_real_number"
    choices = choice_evidence(real, "inr (grind default_tactic)")
    choices["-then-not-at"] = choices.pop("")
    for suffix, outcome in hit_outcomes(finish, repeat=True).items():
        retry = f"""inl (grind default_tactic, (known.borrow-parse_real_number-2.new,
        known.parse_real_number-found-2.result, known.parse_real_number-found-2.ensures.model, {outcome}))"""
        choices[suffix] = choice_evidence(real, retry)[""]
    signed_real = {"-in_err-budget": "(grind default_tactic)"}
    for suffix, choice in choices.items():
        signed_real[suffix] = f"(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, {choice}))"
    for fn, model, proof, evidence in (
        ("parse_signed_number", "Signed", "signed_model", signed),
        ("parse_signed_real_number", "SignedReal", "signed_real_model", signed_real),
    ):
        paths(target, "parser/pattern", fn, pattern_signature(fn), "SignedNumbers", model, proof,
              tuple(k for k in evidence if k), (*args, "budget"), evidence=evidence)
    fn = "signed_number_alone"
    alone = child_call("parse_signed_number", dict.fromkeys(("-then-at", ""), "(grind default_tactic)"))
    paths(target, "parser/pattern", fn, pattern_signature(fn).removeprefix("pub(super) "),
          "SignedNumbers", "Alone", "alone_model", tuple(k for k in alone if k), (*args, "budget"), evidence=alone)


def pattern_entry(target):
    domain = native_edges.PATTERN_LEVEL
    labels = {
        "literal": "literal", "capture": None, "wildcard": None, "value": None,
        "group": "edge", "sequence": "display", "mapping": "model", "class": "model",
    }
    children = tuple(f"parse_{key}_pattern" for key in labels)

    def alternative(name, fallback):
        label = labels[name.split("_")[1]]
        proof = f"known.{name}-found.ensures"
        evidence = f"{proof}.{label}" if label else f"(λ _. {proof}.model)"
        if name in ("parse_group_pattern", "parse_sequence_pattern", "parse_mapping_pattern"):
            evidence += " level"
        return choice_evidence(name, fallback, evidence)

    cases = native_choices.ordered(children, alternative, "known.parse_class_pattern.ensures.model level")
    name = "closed_pattern_raw"
    paths(target, "parser/pattern", name, pattern_signature(name), "PatternEntry", "Raw", "closed_raw_model",
          tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases, domain=domain)
    header = memo_signature("memo_dispatch")
    block = (target / "src/parser.rt").read_text().split(header, 1)[1].split("\n}", 1)[0]
    arms = re.findall(r"(Memoized::\w+) =>", block)
    if len(arms) != 14 or arms.count("Memoized::ClosedPattern") != 1:
        raise ValueError("unexpected closed pattern dispatch")
    child = dispatch_proof(arms, "ClosedPattern", name, "model level")
    paths(target, "parser", "memo_dispatch", header, "PatternEntry", "Dispatch", "dispatch_closed",
          (), MEMO_ARGS, recursive=True, label="patterns", evidence=f"({child})", domain=domain)
    paths(target, "parser", "memoized", memo_signature("memoized"), "PatternEntry", "Lookup", "lookup_closed",
          ("-in_err-found",), MEMO_ARGS, recursive=True, label="patterns", evidence=memo_evidence("patterns level"), domain=domain,
          witnesses=("memo_get.result", "memo_get.ensures.model"))
    name = "parse_closed_pattern"
    paths(target, "parser/pattern", name, pattern_signature(name), "PatternEntry", "Closed", "closed_entry_model",
          ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True, label="patterns",
          evidence=depth_evidence("memoized", "known.memoized.ensures.patterns level refl"), domain=domain)


def class_patterns(target):
    def child(rule, label, index, tail):
        suffix = "" if index == 1 else f"-{index}"
        hit = ("in-Some", "in-Some-found", "in-Some-found-2")[index - 1]
        cases = {}
        for path, outcome in hit_outcomes(tail, hit=hit).items():
            if path == "-in_err-found":
                outcome = outcome.replace("known.in_err-found.", f"known.in_err-found{suffix}.")
                path += suffix
            elif path == "-else-found":
                path += suffix
            cases[path] = f"""(known.borrow-{rule}.new, known.{rule}-found.result,
            known.{rule}-found.ensures.{label}, {outcome})"""
        return cases

    def close(names, saved, suffix=""):
        start = f"(λ {names}. (known.optional-end.result, known.optional-end.ensures.model, "
        return {"-then-not-at" + suffix: start + "inr (grind default_tactic)))",
                "": start + f"inl (grind default_tactic, {saved})))"}

    def head(name, result, tail):
        cases = child("class_head", "edge", 1, {k: f"(λ x cls. {v})" for k, v in tail.items()})
        signature = pattern_signature(name).removeprefix("pub(super) ") if name in (
            "class_without_arguments", "class_positional_keywords") else native_atoms.signature(name)
        paths(target, "parser/pattern", name, signature, "ClassPatterns", result, name + "_model",
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
              evidence={k: f"(λ p pos. {v})" for k, v in cases.items()},
              domain=None if name == rules[0] else native_edges.PATTERN_LEVEL)

    rules = ("class_without_arguments", "class_positional", "class_keywords", "class_positional_keywords")
    head(rules[0], "Without", {
        "-then-not-at": "inr (grind default_tactic)",
        "": """inl (grind default_tactic, (known.no_arguments.result, known.no_arguments.ensures.model,
            grind only (pos, cls, known.class_node.ensures.model)))""",
    })
    plain = close("v pats", """(known.empty_pairs.result, known.empty_pairs.ensures.model,
            grind only (pos, cls, pats, known.class_node.ensures.model))""")
    head(rules[1], "Plain", child("parse_positional_patterns", "gather level", 2, plain))
    named = close("w keys", """grind only (pos, cls, keys, known.new.ensures.value, no_class_patterns,
            known.class_node.ensures.model)""")
    head(rules[2], "Keywords", child("parse_keyword_patterns", "model level", 2, named))
    last = close("w keys", "grind only (pos, cls, pats, keys, known.class_node.ensures.model)", "-2")
    mixed = {k: f"(λ v pats. inl (grind default_tactic, {v}))"
             for k, v in child("parse_keyword_patterns", "model level", 3, last).items()}
    mixed["-then-not-at"] = "(λ v pats. inr (grind default_tactic))"
    head(rules[3], "Mixed", child("parse_positional_patterns", "gather level", 2, mixed))

    def attempt(child, fallback):
        call = f"known.{child}-found.ensures.model"
        return choice_evidence(child, fallback, call if child == rules[0] else call + " level")

    name = "parse_class_pattern"
    last = "known.class_positional_keywords.ensures.model level"
    cases = native_choices.descending(native_choices.ordered(rules, attempt, last))
    paths(target, "parser/pattern", name, pattern_signature(name), "ClassPatterns", "Choice", "class_choice_model",
          tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases,
          domain=native_edges.PATTERN_LEVEL)
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.FileTail use empty_eq as no_class_patterns\n" + lib.read_text())


def pattern_class(target):
    header = """fn class_node(
    state: &mut Parser,
    pos: usize,
    end: usize,
    cls: NodeId,
    arguments: &ClassArguments,
) -> Step<NodeId>"""
    steps = (
        ("patterns", "add_list", "", ""),
        ("kwd_attrs", "push_identifiers", "", "-3"),
        ("kwd_patterns", "add_list", "-2", "-4"),
    )
    cases = {}
    for count in range(1, len(steps) + 2):
        failure = steps[count - 1][0] if count <= len(steps) else None
        term = "(refl, known.end-state)" if failure else "known.finish.ensures.model"
        for field, op, borrow, deref in reversed(steps[:count]):
            status = "err" if field == failure else "ok"
            path = f"known.in_{status}-{field}"
            ranges = "" if field != "kwd_attrs" else """known.keyword_ranges-names.result,
        grind only (known.deref-2.ensures.value, known.keyword_ranges-names.ensures.model),
        """
            term = f"""({ranges}known.borrow-{op}{borrow}.new, {status.title()} {path}.field-0,
        grind only (known.deref{deref}.ensures.value, {path}.is, known.{op}-{field}.ensures.model),
        {term})"""
        cases[f"-in_err-{failure}" if failure else ""] = term
    paths(target, "parser/pattern", "class_node", header, "PatternClass", "Class", "class_node_model",
          tuple(k for k in cases if k), ("state.old", "state.new", "pos", "end", "cls", "arguments.now"),
          evidence=cases)


def keyword_ranges(target):
    module = "Rattle.seedbed_python.specs.KeywordRanges"
    file = target / "proofs/Invariants.antt"
    old = """parser-pattern-keyword_ranges = record {
  loop-index = λ _. Unit {0};"""
    new = """parser-pattern-keyword_ranges = record {
  loop-index = λ now. TrackRanges now.args.state.now now.args.keys.now now.ranges now.index;"""
    file.write_text(f"from {module} use Track as TrackRanges\n" + link.replace_once(file.read_text(), old, new))
    args = ("state.now", "keys.now")
    signature = "fn keyword_ranges(state: &Parser, keys: &[Option<NodeId>]) -> Vec<TextRange>"
    paths(target, "parser/pattern", "keyword_ranges", signature, "KeywordRanges", "Ranges", "keyword_ranges_model",
          (), args, witnesses=("loop-index.index", "loop-index.invariant"), evidence="(grind with_elements)")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_ranges, step_ranges\n{needs}")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    for ending, proof in (
        ("init", f"grind only (known.new-ranges.ensures.value, begin_ranges {inputs})"),
        ("preserved", f"""let step = step_ranges {inputs}
        known.loop-index.ranges known.loop-index.index known.element-keys.value known.after-match-item.ranges
        known.loop-index.invariant (grind with_elements) known.element-keys.is
        (elim known.after-match-item.branch [
          | inl way ↦ (λ no. absurd (grind only (no, way.in-Some.is)), λ k eq.
              (way.node_text_range.result,
               grind only (way.node_text_range.ensures.model, eq, way.in-Some.is),
               grind only (way.push.ensures.value, way.ranges-is),
               grind only (known.ranges-loop-index.ranges-facts.0, known.wide_words.address_space)))
          | inr way ↦ (λ _. way.ranges-is, λ k eq. absurd (grind only (eq, way.in-None.is)))
        ]) in
    grind (with_elements, step)"""),
    ):
        goal = f"parser-pattern-keyword_ranges-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def mapping_choice(target):
    def attempt(child, fallback):
        call = f"known.{child}-found.ensures.model"
        return choice_evidence(child, fallback, call if child == "mapping_rest_only" else call + " level")

    children = ("mapping_rest_only", "mapping_items_rest", "mapping_items_only")
    order = native_choices.ordered(children, attempt, "known.mapping_items_only.ensures.model level")
    left = "grind only (known.at.ensures.value, known.if-not-at.is)"
    right = "grind only (known.at-2.ensures.value, known.if-at.is)"
    branches = {
        "-then-not-at": "inr (grind default_tactic)",
        "-then-at": f"""inl ({left}, ((λ _. (known.empty_pairs.result, known.empty_pairs.ensures.model,
            known.mapping_node.ensures.model)), λ away. absurd (away ({right}))))""",
    }
    for path, term in order.items():
        branches[path] = f"""inl ({left}, ((λ close. absurd
            (grind only (close, known.at-2.ensures.value, known.if-at.is))), λ _. {term}))"""
    cases = native_choices.descending(branches)
    name = "parse_mapping_pattern"
    paths(target, "parser/pattern", name, pattern_signature(name), "MappingChoice", "Mapping",
          "mapping_pattern_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases,
          domain=native_edges.PATTERN_LEVEL)


def pattern_rest(target):
    for mixed in (False, True):
        stored = "grind only (pos, items, known.mapping_node.ensures.model)" if mixed else (
            "(known.empty_pairs.result, known.empty_pairs.ensures.model, "
            "grind only (pos, known.mapping_node.ensures.model))")
        suffix = "-2" if mixed else ""
        close = "(λ x value e end. (known.optional-end.result, known.optional-end.ensures.model, "
        finish = {
            "-then-not-at" + suffix: close + "inr (grind default_tactic)))",
            "": close + f"""inl (grind default_tactic, (known.node_range-name.result, grind default_tactic,
                grind only (end, known.node_range-name.ensures.model),
                {stored}))))""",
        }
        calls = {}
        for path, outcome in hit_outcomes(finish, repeat=mixed).items():
            if path == "-else-found":
                path += suffix
            calls[path] = f"""(known.borrow-parse_double_star_pattern.new,
            known.parse_double_star_pattern-found.result, (λ _. known.parse_double_star_pattern-found.ensures.model),
            {outcome})"""
        if mixed:
            tail = {k: f"(λ v items. inl (grind default_tactic, {term}))" for k, term in calls.items()}
            tail["-then-not-at"] = "(λ v items. inr (grind default_tactic))"
            calls = child_call("parse_items_pattern", tail, "known.parse_items_pattern-found.ensures.model level")
            name, result, proof = "mapping_items_rest", "Mixed", "mapping_mixed_model"
            header = pattern_signature(name).removeprefix("pub(super) ")
        else:
            name, result, proof = "mapping_rest_only", "RestOnly", "mapping_rest_model"
            header = native_atoms.signature(name)
        paths(target, "parser/pattern", name, header, "PatternRest", result, proof,
              tuple(k for k in calls if k), MEMO_ARGS[:-1], recursive=mixed,
              evidence={k: f"(λ p pos. (known.requires, {v}))" for k, v in calls.items()},
              domain=native_edges.PATTERN_LEVEL if mixed else None)


def pattern_end(target):
    optional = "(λ v items. (known.optional-end.result, known.optional-end.ensures.model, "
    finish = {
        "-then-not-at": optional + "inr (grind default_tactic)))",
        "": optional + """inl (grind default_tactic,
            grind only (pos, items, known.mapping_node.ensures.model))))""",
    }
    calls = child_call("parse_items_pattern", finish, "known.parse_items_pattern-found.ensures.model level")
    name = "mapping_items_only"
    paths(target, "parser/pattern", name, pattern_signature(name).removeprefix("pub(super) "),
          "PatternEnd", "Only", "mapping_items_model", tuple(k for k in calls if k), MEMO_ARGS[:-1],
          recursive=True, evidence={k: f"(λ p pos. (known.requires, {v}))" for k, v in calls.items()},
          domain=native_edges.PATTERN_LEVEL)


def pattern_mapping(target):
    header = """fn mapping_node(
    state: &mut Parser,
    pos: usize,
    end: usize,
    items: &(Vec<Option<NodeId>>, Vec<NodeId>),
    rest: Option<TextRange>,
) -> Step<NodeId>"""
    cases = {}
    for branch in ("-in_err-keys", "-in_err-patterns", ""):
        term = "(refl, known.end-state)" if branch else "known.finish.ensures.model"
        for field, borrow, deref in (("patterns", "-2", "-3"), ("keys", "", "-2")):
            if branch == "-in_err-keys" and field == "patterns":
                continue
            status = "err" if branch == f"-in_err-{field}" else "ok"
            path = f"known.in_{status}-{field}"
            term = f"""(known.borrow-add_list{borrow}.new, {status.title()} {path}.field-0,
        grind only (known.deref{deref}.ensures.value, {path}.is, known.add_list-{field}.ensures.model),
        {term})"""
        cases[branch] = f"""known.present_nodes-keys.result
        (grind only (known.deref.ensures.value, known.present_nodes-keys.ensures.model)) {term}"""
    paths(target, "parser/pattern", "mapping_node", header, "PatternMapping", "Mapping", "mapping_node_model",
          ("-in_err-keys", "-in_err-patterns"), ("state.old", "state.new", "pos", "end", "items.now", "rest"),
          evidence=cases)


def pattern_gather(target):
    def signature(name):
        return pattern_signature(name).replace("Step<NodeId>", "Step<(Vec<Option<NodeId>>, Vec<NodeId>)>")

    header = signature("gather_pairs").removeprefix("pub(super) ").replace(") ->", "    which: PairItem,\n) ->")
    finish = {}
    for branch in ("-in_err-sequence", ""):
        result = "Err known.in_err-sequence.field-0" if branch else "Ok known.in_ok-sequence.field-0"
        status = "err" if branch else "ok"
        end = "(refl, refl)" if branch else "known.matched.ensures.value"
        finish[branch] = f"""(λ x eq. (known.singleton_optional.result, known.singleton_seq.result,
            {result}, grind only (eq, known.singleton_optional.ensures.model),
            grind only (eq, known.singleton_seq.ensures.model),
            grind only (tag, known.in_{status}-sequence.is, known.repeat_pair_item-sequence.ensures.model level), {end}))"""
    calls = child_call("parse_pair_item", finish, "known.parse_pair_item-found.ensures.model level k tag")
    paths(target, "parser/pattern", "gather_pairs", header, "PatternGather", "Read", "pattern_gather_model",
          tuple(k for k in calls if k), (*MEMO_ARGS[:-1], "which"), recursive=True,
          evidence={k: f"(λ k tag. {v})" for k, v in calls.items()}, domain=native_edges.PATTERN_LEVEL)
    for name, result, tag in (("parse_items_pattern", "Items", "key_value"),
                              ("parse_keyword_patterns", "Keywords", "Keyword")):
        evidence = depth_evidence("gather_pairs", f"known.gather_pairs.ensures.model level model.PairItem-{tag}-con refl")
        paths(target, "parser/pattern", name, signature(name), "PatternGather", result,
              f"pattern_{result.lower()}_model", ("-in_err-budget",), MEMO_ARGS[:-1], recursive=True,
              evidence=evidence, domain=native_edges.PATTERN_LEVEL)


def pattern_loop(target):
    header = """fn repeat_pair_item(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    which: PairItem,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError>"""
    args = ("source.now", "state.old", "budget", "which", "sequence")
    ensure_model(target, "parser/pattern", header, "PatternLoop", "Repeat", (*args, "state.new"),
                 recursive=True, domain=native_edges.PATTERN_LEVEL)
    module = "Rattle.seedbed_python.specs.PatternLoop"
    inv = target / "proofs/Invariants.antt"
    old = """parser-pattern-repeat_pair_item = record {
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
    initial = " ".join(f"now.args.{arg}" for arg in args)
    layers = "use Rattle.seedbed_python.specs.PatternEntry as patternentry\n"
    new = old[:-1] + f" ×\n      ((level : ℕ) → TrackPatterns (patternentry.layer level) {initial} now.state.old now.sequence);"
    inv.write_text(layers + f"from {module} use Track as TrackPatterns\n" + link.replace_once(inv.read_text(), old, new))
    inputs = "(patternentry.layer level) " + " ".join(f"known.args.{arg}" for arg in args)
    current = """known.loop-state.state
    (record { keys = known.loop-state.sequence-keys; values = known.loop-state.sequence-values;
              end = known.loop-state.sequence-end })"""
    call = f"""{current} known.borrow-parse_pair_item.new known.parse_pair_item-found.result
    (known.loop-state.invariant.1 level) (inl (grind only (known.at.ensures.value, known.if-not-at.is),
        known.parse_pair_item-found.ensures.model level))"""
    end = f"λ level. end_pattern_pairs {inputs} known.args.state.new _\n    "
    proofs = {
        "loop-state-init": f"(grind default_tactic, λ level. begin_pattern_pairs {inputs})",
        "loop-state-preserved": f"""(grind only (known.loop-state.invariant.0,
    known.parse_pair_item-found.ensures.frame), λ level. keep_pattern_pair {inputs}
    {call} known.in-Some.field-0 (record {{ keys = known.borrow-push.new;
        values = known.borrow-push-then-end-end.new; end = known.in-Some.field-0.end }})
    (grind only (known.in_ok-found.is, known.in-Some.is)) known.if-end-end.is
    (known.push.ensures.value, known.push-then-end-end.ensures.value, refl,
     grind only (known.ranges-loop-state.sequence-keys-facts.0, known.wide_words.address_space),
     grind only (known.ranges-loop-state.sequence-values-facts.0, known.wide_words.address_space)))""",
        "returns-then-not-at-clause-model": f"""{end}{current} known.loop-state.state (Ok None)
    (known.loop-state.invariant.1 level) (inr (grind only (known.at.ensures.value, known.if-not-at.is), (refl, refl)))
    (λ _. inr (inl (refl, (refl, known.end-state))))""",
        "returns-in_err-found-clause-model": f"""{end}{call}
    (λ _. inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
        "returns-clause-model": f"""{end}{call}
    (λ _. inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind only (known.in_ok-found.is, way.in-Some.is), inl (way.if-end-end.is, (refl, known.end-state)))
      | inr way ↦ inl (grind only (known.in_ok-found.is, way.in-None.is), (refl, known.end-state))
    ]))""",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = f"from {module} use begin_pattern_pairs, keep_pattern_pair, end_pattern_pairs\n"
    if layers not in lib.read_text():
        use += layers
    text = link.replace_once(lib.read_text(), needs, use + needs)
    for ending, proof in proofs.items():
        goal = f"parser-pattern-repeat_pair_item-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def pattern_pairs(target):
    key = choice_evidence("parse_literal_expr", "(λ _. known.parse_attr.ensures.model)",
                          "known.parse_literal_expr-found.ensures.literal")
    tail = {"-then-not-at": "(λ k key. inr (grind default_tactic))"}
    finish = "(λ v value. (grind default_tactic, refl))"
    for suffix, term in hit_outcomes(finish, repeat=True).items():
        if suffix == "-else-found":
            suffix += "-2"
        tail[suffix] = f"""(λ k key. inl (grind default_tactic, (known.args.state.new,
            known.parse_pattern-found.result, known.parse_pattern-found.ensures.model level, {term})))"""
    entry = native_choices.descending(child_call("key_literal_or_attr", tail))
    named = {}
    for branch in ("-in_err-name", ""):
        result = "Err known.in_err-name.field-0" if branch else "Ok known.in_ok-name.field-0"
        status = "err" if branch else "ok"
        named[branch] = f"""(λ v value. (known.args.state.new, {result}, grind default_tactic,
            grind only (known.in_{status}-name.is, pos, known.add_name-name.ensures.model), grind default_tactic))"""
    attribute = {"-then-not-at": "(λ p pos. grind default_tactic)"}
    for path, term in child_call("parse_pattern", named, "known.parse_pattern-found.ensures.model level").items():
        attribute[path] = f"(λ p pos. ((λ starts. {term}), grind default_tactic))"

    def signature(name):
        return pattern_signature(name).replace("Step<NodeId>", "Step<(Option<NodeId>, NodeId)>")

    for name, result, proof, facts in (
        ("key_literal_or_attr", "Key", "pattern_key_model", key),
        ("parse_key_value_pattern", "Field", "key_value_pattern_model", entry),
        ("parse_keyword_pattern", "Keyword", "keyword_pattern_model", native_choices.descending(attribute)),
    ):
        header = signature(name)
        if name == "key_literal_or_attr":
            header = pattern_signature(name).removeprefix("pub(super) ")
        paths(target, "parser/pattern", name, header, "PatternPair", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts,
              domain=None if name == "key_literal_or_attr" else native_edges.PATTERN_LEVEL)
    header = signature("parse_pair_item").removeprefix("pub(super) ").replace(") ->", "    which: PairItem,\n) ->")
    arms = [f"(_, _, way.in-{arm}.is, way.value-is, way.parse_{rule}_pattern.ensures.model level)"
            for arm, rule in (("KeyValue", "key_value"), ("Keyword", "keyword"))]
    paths(target, "parser/pattern", "parse_pair_item", header, "PatternPair", "Item", "pair_item_model",
          (), (*MEMO_ARGS[:-1], "which"), recursive=True, evidence=native_rules.branches(arms, "which"),
          domain=native_edges.PATTERN_LEVEL)


def soft_prefix(calls):
    test = """(λ p pos. (known.at_soft_keyword.result, known.at_soft_keyword.ensures.model,
        grind default_tactic, """
    cases = {"-then-not-at_soft_keyword": test + "grind default_tactic, grind default_tactic))"}
    for suffix, term in calls.items():
        cases[suffix] = test + f"(λ yes. (known.at_soft_keyword.ensures.bound yes, {term})), grind default_tactic))"
    return native_choices.descending(cases)


def match_statement(target):
    head = """(λ x subject. ((λ _. (known.borrow-repeat_case_block.new, known.repeat_case_block-cases.result,
        grind only (known.repeat_case_block-cases.ensures.action level, known.new.ensures.value, known.first.is),
        """
    ok = head + "inr (known.in_ok-cases.field-0, known.in_ok-cases.is, "
    tail = {
        "-then-not-at": "(λ x subject. (grind default_tactic, grind default_tactic))",
        "-in_err-cases": head + """inl (known.in_err-cases.field-0, known.in_err-cases.is, refl, known.end-state))),
            grind default_tactic))""",
        "-then-not-at-2": ok + """elim known.after-if-end-first-2.branch [
          | inl way ↦ inl (grind default_tactic, grind default_tactic)
          | inr way ↦ inr (grind default_tactic, inr (grind default_tactic, grind default_tactic, known.end-state))
        ]))), grind default_tactic))""",
    }
    finish = "grind only (pos, subject, known.finish_solid.ensures.model)"
    stores = native_actions.allocations((("cases_list", "cases.items"),), finish,
                                        "known.borrow-repeat_case_block.new", sources={"cases": "known.in_ok-cases.field-0"})
    for path, term in stores.items():
        tail[path] = ok + f"""inr (grind default_tactic, inl (grind default_tactic, {term}))))),
            grind default_tactic))"""
    facts = soft_prefix(child_call("parse_subject_expr", tail, "known.parse_subject_expr-found.ensures.action"))
    paths(target, "parser/pattern", "parse_match_stmt", pattern_signature("parse_match_stmt"),
          "MatchStatement", "Parse", "match_statement_model", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, label="action", domain="lines", evidence=facts)


TARGET_LEVEL = ("TargetList", "Enabled")


def comprehension_tails(dictionary):
    finish = ("grind only (elt, key, known.finish.ensures.model)" if dictionary else
              "grind only (elt, known.finish.ensures.model)")
    stores = native_actions.allocations((("generators", "clauses.value"),), finish,
                                        "known.borrow-parse_for_if_clauses.new",
                                        sources={"clauses": "known.in-Some-found.field-0"})
    close = "(λ v items. (known.args.pos, known.in-Some-found.field-0.value, pos, items, "
    exits = {"-then-not-at-2": close + "inr (grind default_tactic)))"}
    for path, term in stores.items():
        exits[path] = close + f"inl (grind default_tactic, {term})))"
    after = {}
    if dictionary:
        after["-else-value"] = "(λ x elt. inl (grind only (elt, known.in-None-value.is), (grind default_tactic)))"
    for path, outcome in hit_outcomes(exits, repeat=True).items():
        suffix = "-else-found-2" if path == "-else-found" else path
        proof = f"""(known.borrow-parse_for_if_clauses.new,
            known.parse_for_if_clauses-found.result, known.parse_for_if_clauses-found.ensures.model level, {outcome})"""
        if dictionary:
            proof = f"inr (known.in-Some-value.field-0, grind only (elt, known.in-Some-value.is), λ k key. {proof})"
        after[suffix] = f"(λ x elt. {proof})"
    return after


def comprehension_displays(target):
    for name, result in (("parse_genexp", "Generator"), ("parse_listcomp", "ListComp"),
                         ("parse_setcomp", "SetComp"), ("parse_dictcomp", "DictComp")):
        after = comprehension_tails(result == "DictComp")
        if result == "DictComp":
            child = "parse_kvpair"
            item = "known.parse_kvpair-found.ensures.model level"
        else:
            child, lift = ("genexp_element", "element") if name == "parse_genexp" else ("parse_named_expression", "named")
            item = f"(λ ready. known.{child}-found.ensures.named (clauserun.{lift} level _ _ _ _ ready))"
        cases = {"-then-not-at": "(λ p pos. inr (grind default_tactic))"}
        if name == "parse_genexp":
            item = f"inr ({UNKEYED}, {item})"
            cases["-then-keyword_argument"] = f"""(λ p pos. inl (grind default_tactic, (known.args.state.old, Ok None,
        inl ({KEYED}, (refl, refl)), inr (inl (refl, (grind default_tactic))))))"""
        for path, term in child_call(child, after, item).items():
            cases[path] = f"(λ p pos. inl (grind default_tactic, {term}))"
        facts = native_choices.descending(cases)
        paths(target, "parser/expression", name, pattern_signature(name), "Comprehension", result,
              result.lower() + "_model", tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True,
              evidence=facts, label="comprehension", domain=("ClauseRun", "inputs"))


def comprehension_clauses(target):
    repeat_nodes(target, "parser/comprehension", "repeat_for_if_clause", "parse_for_if_clause",
                 "ClauseRun", "clauses", explicit_frame=True)
    name = "parse_for_if_clauses"
    signature = pattern_signature(name).replace("NodeId", "Vec<NodeId>")
    batch = """known.new.result, known.new.ensures.value, known.repeat_for_if_clause-sequence.result,
        known.repeat_for_if_clause-sequence.ensures.model level, """
    result = "inr (known.in_ok-sequence.field-0, known.in_ok-sequence.is, grind default_tactic)"
    exits = {"-in_err-sequence": "inl (known.in_err-sequence.field-0, known.in_err-sequence.is, refl)",
             "-then-end-pos": result, "": result}
    calls = native_choices.descending({k: f"({batch}{term})" for k, term in exits.items()})
    paths(target, "parser/comprehension", name, signature, "ForClauses", "Parse", "clauses_model",
          tuple(k for k in calls if k), MEMO_ARGS[:-1], recursive=True, evidence=calls, domain=TARGET_LEVEL)


def comprehension_clause(target):
    header = pattern_signature("clause_after_for").removeprefix("pub(super) ").replace(
        "    budget: usize,", "    budget: usize,\n    is_async: u32,")
    finish = "grind only (pos, target, iter, flag, known.finish.ensures.model)"
    stores = native_actions.allocations((("ifs", "conditions.items"),), finish,
                                        "known.borrow-repeat_if_condition.new",
                                        sources={"conditions": "known.in_ok-conditions.field-0"})
    start = """(λ y iter. (known.borrow-repeat_if_condition.new, known.repeat_if_condition-conditions.result,
         grind only (known.repeat_if_condition-conditions.ensures.comma, known.new.ensures.value), """
    tails = {"-in_err-conditions": start + """inl (known.in_err-conditions.field-0,
        known.in_err-conditions.is, refl, known.end-state)))"""}
    for path, term in stores.items():
        tails[path] = start + f"inr (known.in_ok-conditions.field-0, known.in_ok-conditions.is, {term})))"
    after = {"-then-not-at": "(λ x target. inr (grind default_tactic))"}
    for path, outcome in hit_outcomes(tails, repeat=True).items():
        suffix = "-else-found-2" if path == "-else-found" else path
        after[suffix] = f"""(λ x target. inl (grind default_tactic, (known.borrow-parse_disjunction.new,
            known.parse_disjunction-found.result, known.parse_disjunction-found.ensures.logic, {outcome})))"""
    calls = child_call("parse_star_targets", after, "known.parse_star_targets-found.ensures.targets level")
    body = {k: f"""(known.if-is_async-eq1.target_pos, elim known.if-is_async-eq1.branch [
        | inl way ↦ inl (grind default_tactic)
        | inr way ↦ inr (grind default_tactic)
    ], grind only (known.requires, known.if-is_async-eq1.branch), λ p pos a flag. {v})""" for k, v in calls.items()}
    paths(target, "parser/comprehension", "clause_after_for", header, "ForClause", "Body", "clause_after_for_model",
          tuple(k for k in body if k), (*MEMO_ARGS[:-1], "is_async"), recursive=True, evidence=body, domain=TARGET_LEVEL)
    branches = native_choices.descending({
        "-then-not-at": "inl (grind default_tactic, inr (grind default_tactic))",
        "-then-at": "inl (grind default_tactic, inl (grind default_tactic, known.clause_after_for.ensures.model level))",
        "-then-not-at-2": "inr (grind default_tactic, inr (grind default_tactic))",
        "": "inr (grind default_tactic, inl (grind default_tactic, known.clause_after_for-2.ensures.model level))",
    })
    name = "parse_for_if_clause"
    paths(target, "parser/comprehension", name, pattern_signature(name), "ForClause", "Clause", "for_if_clause_model",
          tuple(k for k in branches if k), MEMO_ARGS[:-1], recursive=True, evidence=branches, domain=TARGET_LEVEL)


def case_block(target):
    stores = native_actions.allocations((("body_list", "body.value"),), initial="known.borrow-parse_block.new",
                                        sources={"body": "known.in-Some-found-2.field-0"})
    save = {k: f"""(λ v items. (known.args.pos, known.in-Some.field-0.value, known.match-found-2.value-field-0,
        known.in-Some-found-2.field-0.value, pos, pat, guard, items, {v}))""" for k, v in stores.items()}
    colon = {"-then-not-at": "inr (grind default_tactic)"}
    for path, outcome in hit_outcomes(save, repeat=True, hit="in-Some-found-2").items():
        suffix = "-else-found-2" if path == "-else-found" else path.replace("in_err-found-2", "in_err-found-3")
        outcome = outcome.replace("in_err-found-2", "in_err-found-3")
        colon[suffix] = f"""inl (grind default_tactic, (known.borrow-parse_block.new,
            known.parse_block-found.result, known.parse_block-found.ensures.action level, {outcome}))"""
    first = """(λ x pat. (known.borrow-parse_guard.new, known.parse_guard-found.result,
        known.parse_guard-found.ensures.edge, """
    tails = {"-in_err-found-2": first + """inl (known.in_err-found-2.field-0, known.in_err-found-2.is,
        refl, known.end-state)))"""}
    for path, term in colon.items():
        tails[path] = first + f"""inr (known.in_ok-found-2.field-0, known.in_ok-found-2.is,
        (known.match-found-2.value-field-0, known.match-found-2.value-field-1,
         elim known.match-found-2.branch [
           | inl way ↦ grind default_tactic
           | inr way ↦ grind default_tactic
         ], λ y guard. {term}))))"""
    proof = "(λ ready. known.parse_patterns-found.ensures.model ready.0 ready.1)"
    facts = soft_prefix(child_call("parse_patterns", tails, proof))
    paths(target, "parser/pattern", "parse_case_block", pattern_signature("parse_case_block"),
          "CaseBlock", "Case", "case_block_model", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, label="action", domain="lines", evidence=facts)


def pattern_sequence(target):
    finish = {}
    for branch in ("-in_err-patterns", ""):
        tag = "err" if branch else "ok"
        result = "Err known.in_err-patterns.field-0" if branch else "Ok known.in_ok-patterns.field-0"
        end = "(refl, known.end-state)" if branch else "known.finish.ensures.model"
        finish[branch] = f"""(λ v items. (known.args.pos, known.in-Some.field-0.value, pos, items,
            (known.borrow-add_list.new, {result},
             grind only (known.deref.ensures.value, known.in_{tag}-patterns.is,
                 known.add_list-patterns.ensures.model), {end})))"""
    child = "parse_open_sequence_pattern"
    calls = child_call(child, finish, f"known.{child}-found.ensures.gather level")
    sequence = {k: f"(λ p pos. {term})" for k, term in calls.items()}
    choices = native_choices.descending(choice_evidence(
        "patterns_sequence", "known.parse_pattern.ensures.model level", "known.patterns_sequence-found.ensures.model level"))
    for name, signature, result, proof, facts in (
        ("patterns_sequence", native_atoms.signature("patterns_sequence"), "Sequence",
         "patterns_sequence_model", sequence),
        ("parse_patterns", pattern_signature("parse_patterns"), "Patterns", "patterns_model", choices),
    ):
        paths(target, "parser/pattern", name, signature, "PatternSequence", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts,
              domain=native_edges.PATTERN_LEVEL)


def pattern_as(target):
    finish = """(grind default_tactic, (known.node_range-name.result, known.node_range-name.ensures.model,
            grind only (pos, same, known.finish.ensures.model)))"""
    after = {"-then-not-at": "(λ v same. inr (grind default_tactic))"}
    for suffix, term in hit_outcomes(finish, repeat=True).items():
        if suffix == "-else-found":
            suffix += "-2"
        after[suffix] = f"""(λ v same. inl (grind default_tactic, (known.borrow-parse_pattern_capture_target.new,
            known.parse_pattern_capture_target-found.result, known.parse_pattern_capture_target-found.ensures.model,
            {term})))"""
    calls = child_call("parse_or_pattern", after, "known.parse_or_pattern-found.ensures.model level")
    capture = {key: f"(λ p pos. {term})" for key, term in calls.items()}
    choice = choice_evidence("parse_as_pattern", "known.parse_or_pattern.ensures.model level",
                             "known.parse_as_pattern-found.ensures.model level")
    maybe = choice_evidence("parse_star_pattern", "known.parse_pattern.ensures.model level",
                            "(λ _. known.parse_star_pattern-found.ensures.model)")
    for name, result, proof, branches in (
        ("parse_as_pattern", "As", "as_pattern_model", capture),
        ("parse_pattern", "Pattern", "pattern_choice_model", choice),
        ("parse_maybe_star_pattern", "Item", "maybe_star_pattern_model", maybe),
    ):
        facts = native_choices.descending(branches)
        paths(target, "parser/pattern", name, pattern_signature(name), "PatternAs", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts,
              domain=native_edges.PATTERN_LEVEL)


def pattern_or(target):
    finish = {}
    for branch in ("-in_err-sequence", "-then-end-end", "-in_err-patterns", ""):
        result, status = "Ok known.in_ok-sequence.field-0", "ok"
        if branch == "-in_err-sequence":
            result, status = "Err known.in_err-sequence.field-0", "err"
            post = "(refl, known.end-state)"
        elif branch == "-then-end-end":
            post = "inl (known.if-end-end.is, refl, known.end-state)"
        else:
            entered = "err" if branch else "ok"
            ids = "Err known.in_err-patterns.field-0" if branch else "Ok known.in_ok-patterns.field-0"
            node = "(refl, known.end-state)" if branch else "known.finish.ensures.model"
            post = f"""inr (grind only known.if-end-end.is, (known.borrow-add_list.new, {ids},
                grind only (known.deref.ensures.value, known.in_{entered}-patterns.is,
                    known.add_list-patterns.ensures.model), {node}))"""
        finish[branch] = f"""(known.first_item-start.result, known.borrow-repeat_separated.new, {result},
            known.first_item-start.ensures.model,
            grind only (known.in_{status}-sequence.is, known.repeat_separated-sequence.ensures.lines
                model.Separated-vbar_closed_pattern-con refl (closed_item level)), {post})"""
    first = """patternentry.select_closed known.args.source.now known.args.state.old
            known.borrow-parse_closed_pattern.new known.args.pos known.in_ok-budget.field-0
            known.parse_closed_pattern-found.result (known.parse_closed_pattern-found.ensures.lookup,
            known.parse_closed_pattern-found.ensures.patterns) level"""
    calls = child_call("parse_closed_pattern", finish, first)
    facts = native_choices.descending(calls)
    name = "parse_or_pattern"
    paths(target, "parser/pattern", name, pattern_signature(name), "PatternOr", "Or", "or_pattern_model",
          tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts,
          domain=native_edges.PATTERN_LEVEL)
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.StatementItems use bar as closed_item\n" + lib.read_text())


def literal_choices(target):
    header = "fn match_value(state: &mut Parser, pos: usize, value: &Hit<NodeId>) -> Step<NodeId>"
    paths(target, "parser/pattern", "match_value", header, "LiteralChoice", "Value", "match_value_model",
          (), ("state.old", "state.new", "pos", "value.now"), evidence="known.finish.ensures.model")
    for pattern in (True, False):
        name = "parse_literal_pattern" if pattern else "parse_literal_expr"
        singleton = "match_singleton" if pattern else "constant_singleton"
        strings = "parse_strings" if pattern else "literal_strings"
        children = ("signed_number_alone", "parse_complex_number", strings, singleton, singleton, singleton)

        def constant(index):
            tag = ("none", "True", "False")[index - 3]
            suffix = ("-found", "-found-2", "")[index - 3]
            return f"""(λ _ src s p d text same pos budget.
                known.{singleton}{suffix}.ensures.model s p model.Singleton-{tag}-con same pos refl)"""

        def choice(index, tail):
            child = children[index]
            if index >= 3:
                return choice_evidence(child, tail, constant(index), occurrence=index - 2)
            if child == strings:
                label = "strings" if pattern else "gate"
                proof = f"known.{child}-found.ensures.{label}"
            else:
                proof = f"(λ _. known.{child}-found.ensures.model)"
            if not pattern:
                return choice_evidence(child, tail, proof)
            prefix = f"(known.borrow-{child}.new, known.{child}-found.result, {proof}, "
            suffix = ("", "-in-Some", "-in-Some-2")[index]
            return {
                "-in_err-found": prefix + "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))",
                "-in-Some": prefix + f"""inr (inr (known.in-Some.field-0, grind default_tactic,
                    known.match_value{suffix}.ensures.model)))""",
                "": prefix + f"inr (inl (grind default_tactic, {tail})))",
            }

        calls = native_choices.ordered(range(len(children)), choice, constant(5))
        facts = native_choices.descending(calls)
        model = "Pattern" if pattern else "Expression"
        paths(target, "parser/pattern", name, pattern_signature(name), "LiteralChoice", model,
              name.removeprefix("parse_") + "_model", tuple(k for k in facts if k), MEMO_ARGS[:-1],
              recursive=True, evidence=facts, label="literal")


def complex_numbers(target):
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    signature = """fn complex(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Complex,
) -> Step<NodeId>"""
    finish = "(known.complex_operator.result, known.complex_operator.ensures.value, known.finish.ensures.model)"
    cases = {"-then-not-at": "inr (grind default_tactic)"}
    for suffix, outcome in hit_outcomes(finish, repeat=True).items():
        branch = "-else-found-2" if suffix == "-else-found" else suffix
        cases[branch] = f"""inl (grind default_tactic, (known.borrow-parse_imaginary_number.new,
        known.parse_imaginary_number-found.result, known.parse_imaginary_number-found.ensures.model, {outcome}))"""
    first = {suffix: f"(known.complex_token.result, known.complex_token.ensures.value, {case})"
             for suffix, case in cases.items()}
    pair = child_call("parse_signed_real_number", first)
    paths(target, "parser/pattern", "complex", signature, "ComplexNumbers", "Pair", "pair_model",
          tuple(k for k in pair if k), (*args, "which"), evidence=pair)
    alternatives = {"-in_err-budget": "(grind default_tactic)"}
    for suffix, choice in choice_evidence("complex", "known.complex.ensures.model").items():
        alternatives[suffix] = f"(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, {choice}))"
    fn = "parse_complex_number"
    paths(target, "parser/pattern", fn, pattern_signature(fn), "ComplexNumbers", "Complex", "complex_model",
          tuple(k for k in alternatives if k), args, evidence=alternatives)


def import_alias(target):
    args = ("state.old", "state.new")
    signature = "fn alias_after(state: &mut Parser, name: TextRange, pos: usize, after: usize) -> Step<NodeId>"
    paths(target, "parser/import", "alias_after", signature, "ImportAlias", "After", "after_model",
          ("-then-at",), (*args, "name", "pos", "after"), evidence={
              "-then-at": """((λ _. (known.node_range.result, grind default_tactic,
        known.node_range.ensures.model, known.finish.ensures.model)), grind default_tactic)""",
              "": "(grind default_tactic, λ _. known.finish-2.ensures.model)",
          })
    fn = "parse_import_from_as_name"
    signature = pattern_signature(fn).replace("source:", "_source:")
    paths(target, "parser/import", fn, signature, "ImportAlias", "ImportName", "import_name_model",
          ("-in_err-descend", "-then-not-at"), (*args, "pos", "budget"), evidence={
              "-in_err-descend": "(grind default_tactic)",
              "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
              "": """(grind default_tactic, λ _. inl (grind default_tactic,
        (known.node_range-name.result, known.node_range-name.ensures.model, known.alias_after.ensures.model)))""",
          })


def node_shapes(target):
    for fn, ty, model, proof, branches in (
        ("shape_of", "Shape", "Classify", "shape_model", ("-in-Constant", "-in-JoinedStr")),
        ("template_list", "Option<NodeList>", "Template", "template_model", ("-in-TemplateStr",)),
    ):
        signature = f"pub(super) fn {fn}(state: &Parser, id: NodeId) -> {ty}"
        args = ("widen-index.result", "widen-index.ensures.model")
        if fn == "shape_of":
            args += ("widen-index.ensures.value",)
        paths(target, "parser/action", fn, signature, "NodeShape", model, proof,
              ("-then-index-len", *branches), ("state.now", "id"),
              witnesses=args, evidence="(grind with_elements)")


def indexed_positions(target):
    signature = "pub(super) fn node_start(state: &Parser, id: NodeId) -> usize"
    paths(target, "parser/action", "node_start", signature, "NodeText", "Start", "node_start_model",
          ("-then-index-len",), ("state.now", "id"), witnesses=("widen-index.result", "widen-index.ensures.model"),
          evidence="(grind with_elements)")
    signature = "fn interpolation_text(state: &Parser, open: usize, delimiter: usize) -> TextRange"
    paths(target, "parser/string", "interpolation_text", signature, "NodeText", "Interpolation",
          "interpolation_model", (), ("state.now", "«open»", "delimiter"), evidence="(grind with_elements)")


def dotted_alias(target):
    signature = "pub(super) fn node_text_range(state: &Parser, id: NodeId) -> TextRange"
    paths(target, "parser/action", "node_text_range", signature, "NodeText", "Range", "node_text_model",
          ("-then-index-len",), ("state.now", "id"), witnesses=("widen-index.result", "widen-index.ensures.model"),
          evidence="(grind with_elements)")
    name = """(known.node_text_range-range.result, known.node_text_range-range.ensures.model,
         known.alias_after.ensures.model)"""
    evidence = {"-in_err-budget": "(grind default_tactic)"}
    for suffix, term in child_call("parse_dotted_name", name).items():
        evidence[suffix] = f"(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, {term}))"
    fn = "parse_dotted_as_name"
    paths(target, "parser/import", fn, pattern_signature(fn), "DottedAlias", "Parse", "dotted_alias_model",
          tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def comma_lists(target):
    lists = ("del_targets", "star_targets_list_seq", "star_named_expressions", "maybe_sequence_pattern", "positional_patterns")
    for (module, rule, child, label, spec), name in zip(COMMA_LOOPS, lists, strict=True):
        index = {"target": " f", "pattern": " level"}.get(module, "")
        loop = f"known.repeat_{rule}-sequence.ensures.comma{index}"
        outcomes = {}
        for suffix, tag, branch in (("-in_err-sequence", "Err", "in_err-sequence"), ("", "Ok", "in_ok-sequence")):
            finish = "(grind default_tactic)"
            if not suffix and spec != "positional":
                finish = """(known.optional-end.result,
            grind only (known.end-state, known.optional-end.ensures.model), grind default_tactic)"""
            state = "known.end-state, " if spec != "positional" else ""
            outcomes[suffix] = f"""(known.first_item.result, {tag} known.{branch}.field-0,
          known.first_item.ensures.model, grind only ({state}known.{branch}.is, {loop}),
          {finish})"""
        term = target_item(rule, descend=True) if module == "target" else f"known.{child}-found.ensures.{label}"
        evidence = native_choices.descending(child_call(child, outcomes, term))
        model = "CommaLists"
        if module == "target":
            evidence = expression_depth(evidence)
            model = "TargetLoop"
        fn = "parse_" + name
        signature = pattern_signature(fn).replace("Step<NodeId>", "Step<Vec<NodeId>>")
        paths(target, f"parser/{module}", fn, signature, model, name, name + "_model",
              tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence, label="gather",
              domain=native_edges.PATTERN_LEVEL if module == "pattern" else None)


def target_lists(target):
    item = target_item("star_target")
    boundary = dict.fromkeys(("-then-at", ""), "(grind default_tactic)")
    single = child_call("parse_star_target", boundary, f"({item} ready)")
    tail = tuple_items(False, "repeat_star_target", "comma f")
    calls = child_call("parse_star_target", tail, item)
    choice = choice_evidence("single_star_target", "known.star_targets_tuple.ensures.targets f",
                             "known.single_star_target-found.ensures.targets f")
    for name, result, proof, facts in (
        ("single_star_target", "Single", "single_star_model", {k: f"(λ ready. {v})" for k, v in single.items()}),
        ("star_targets_tuple", "Tuple", "target_tuple", calls),
        ("parse_star_targets", "Targets", "star_targets", native_choices.descending(choice)),
    ):
        header = pattern_signature(name)
        if not name.startswith("parse_"):
            header = header.removeprefix("pub(super) ")
        paths(target, "parser/target", name, header, "TargetList", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True,
              evidence=expression_depth(facts), label="targets")


def target_sequences(target):
    tail = {}
    for branch in ("-in_err-sequence", "-then-end-end", ""):
        result, status = "Ok known.in_ok-sequence.field-0", "ok"
        if branch == "-in_err-sequence":
            result, status = "Err known.in_err-sequence.field-0", "err"
            post = "(grind default_tactic)"
        elif branch:
            post = "inl (known.if-end-end.is, grind default_tactic)"
        else:
            post = """inr (grind only known.if-end-end.is, (known.optional-end.result,
              grind only (known.end-state, known.optional-end.ensures.model), grind default_tactic))"""
        tail[branch] = f"""(known.first_item.result, {result}, known.first_item.ensures.model,
            grind only (known.end-state, known.in_{status}-sequence.is, known.repeat_star_target-sequence.ensures.comma f),
            {post})"""
    single = {
        "-then-not-at": "inr (grind default_tactic)",
        "": """inl (grind default_tactic, (known.singleton_seq.result, known.singleton_seq.ensures.model,
            grind default_tactic, grind default_tactic))""",
    }
    call = target_item("star_target")
    choice = choice_evidence("star_targets_several", "known.star_targets_one_comma.ensures.gather f",
                             "known.star_targets_several-found.ensures.gather f")
    for name, result, proof, facts in (
        ("star_targets_several", "Several", "several_targets", child_call("parse_star_target", tail, call)),
        ("star_targets_one_comma", "Single", "single_target_comma", child_call("parse_star_target", single, call)),
        ("parse_star_targets_tuple_seq", "Tuple", "tuple_targets", native_choices.descending(choice)),
    ):
        header = pattern_signature(name).replace("Step<NodeId>", "Step<Vec<NodeId>>")
        if not name.startswith("parse_"):
            header = header.removeprefix("pub(super) ")
        paths(target, "parser/target", name, header, "TargetSequence", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True,
              evidence=expression_depth(facts), label="gather")


def target_name(action, order):
    seen = "grind only (known.at.ensures.value, known.if-at.is)"
    write = f"""inl ({seen}, (known.{action}-name.result, known.at.ensures.bound known.if-at.is,
          known.{action}-name.ensures.model, grind default_tactic))"""
    facts = dict.fromkeys(("-in_err-name", "-then-at"), write)
    facts.update({key: f"inr ({seen}, {term})" for key, term in order.items()})
    return facts


def annotation_tail(finish):
    call = """(known.borrow-annotation_value.new, known.annotation_value-value.result,
            known.annotation_value-value.ensures.annotation f, """
    error = "inl (known.in_err-value.field-0, known.in_err-value.is, grind default_tactic, grind default_tactic))"
    ok = "inr (known.in_ok-value.field-0, known.in_ok-value.is, "
    return {"-in_err-value": f"(λ _. {call}{error})"} | {
        k: f"(λ _. {call}{ok}{term})))" for k, term in finish.items()
    }


def assignment(target):
    children = ("annotated_name", "annotated_target", "chained_assignment", "augmented_assignment")
    choice = native_choices.ordered(children, lambda child, tail: choice_evidence(
        child, tail, f"known.{child}-found.ensures.assignment f"), "known.augmented_assignment.ensures.assignment f")
    cases = expression_depth(native_choices.descending(choice))
    name = "assignment_full"
    paths(target, "parser/statement", name, native_atoms.signature(name), "Assignment", "Full",
          "assignment_full_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
          label="assignment", evidence=cases)

    name = "parse_assignment"
    scan = "grind only (known.no_assignment_marker.ensures.model, known.if-no_assignment_marker.is)"
    paths(target, "parser/statement", name, pattern_signature(name), "Assignment", "Assignment",
          "parse_assignment_model", ("-then-no_assignment_marker",), MEMO_ARGS[:-1], recursive=True,
          label="assignment", evidence={
              "-then-no_assignment_marker": f"(inl ({scan}, (known.no_match.ensures.value, known.end-state)))",
              "": f"(inr ({scan}, known.assignment_full.ensures.assignment))",
          })


def chained_assignment(target):
    value = {"-then-at": """inl (grind only (known.at.ensures.value, known.if-at.is),
            (known.no_match-then-at.ensures.value, known.end-state))"""}
    for suffix, tag, branch, finish in (
        ("-in_err-targets-2", "Err", "in_err-targets-2", "(refl, known.end-state)"),
        ("", "Ok", "in_ok-targets-2", "known.finish.ensures.model"),
    ):
        result = f"{tag} known.{branch}.field-0"
        value[suffix] = f"""inr (grind only (known.at.ensures.value, known.if-at.is),
          (known.borrow-add_list.new, {result},
            change_list known.borrow-parse_annotated_rhs.new known.borrow-add_list.new known.deref.result.now
              known.in_ok-targets.field-0.items known.add_list-targets.result ({result})
              known.add_list-targets.ensures.model known.deref.ensures.value known.{branch}.is, {finish}))"""
    calls = child_call("parse_annotated_rhs", value, "known.parse_annotated_rhs-found.ensures.emission f ready")
    after = {"-in_err-targets": "(refl, known.end-state)",
             "-then-end-pos": "(inl (known.if-end-pos.is, (known.no_match.ensures.value, known.end-state)))"}
    after.update({k: f"(inr (grind only known.if-end-pos.is, λ f ready. {v}))" for k, v in calls.items()})
    cases = {}
    for path, out in after.items():
        tag, field = ("Err", "in_err-targets") if path == "-in_err-targets" else ("Ok", "in_ok-targets")
        cases[path] = f"""known.borrow-repeat_assigned_target.new ({tag} known.{field}.field-0)
    (grind only (known.new.ensures.value, known.{field}.is, known.repeat_assigned_target-targets.ensures.assigned))
    {out}"""
    name = "chained_assignment"
    paths(target, "parser/statement", name, pattern_signature(name).removeprefix("pub(super) "),
          "ChainedAssignment", "Chained", "chained_model", tuple(k for k in cases if k), MEMO_ARGS[:-1],
          recursive=True, label="assignment", evidence=cases)


def assigned_targets(target):
    args = ("source.now", "state.old", "budget", "sequence")
    signature = """fn repeat_assigned_target(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError>"""
    ensure_model(target, "parser/statement", signature, "AssignedTargets", "Repeat", (*args, "state.new"),
                 recursive=True, label="assigned")
    module = "Rattle.seedbed_python.specs.AssignedTargets"
    inv = target / "proofs/Invariants.antt"
    old = """parser-statement-repeat_assigned_target = record {
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
    initial = " ".join(f"now.args.{arg}" for arg in args)
    new = old[:-1] + f" ×\n      TrackAssigned {initial} now.state.old now.sequence;"
    inv.write_text(f"from {module} use Track as TrackAssigned\n" + link.replace_once(inv.read_text(), old, new))
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    current = """known.loop-state.state
    (record { items = known.loop-state.sequence-items; end = known.loop-state.sequence-end })"""
    tracked = """known.loop-state.invariant.1
    (grind only (known.no_assignment_marker.ensures.model, known.if-no_assignment_marker.is))"""
    call = f"""{current} known.borrow-parse_star_targets.new known.parse_star_targets-found.result
    {tracked} known.parse_star_targets-found.ensures.targets"""
    end = f"end_targets {inputs} known.args.state.new _\n    {call}"
    proofs = {
        "loop-state-init": f"(grind default_tactic, begin_targets {inputs})",
        "loop-state-preserved": f"""(grind only (known.loop-state.invariant.0, known.parse_star_targets-found.ensures.frame),
    keep_target {inputs}
    {call} known.in-Some.field-0
    (record {{ items = known.borrow-push.new; end = known.in-Some.field-0.end + 1 }})
    (grind only (known.in_ok-found.is, known.in-Some.is)) (grind only (known.at.ensures.value, known.if-not-at.is))
    (known.push.ensures.value, refl,
        grind only (known.ranges-loop-state.sequence-items-facts.0, known.wide_words.address_space)))""",
        "returns-then-no_assignment_marker-clause-assigned": f"""skip_targets {inputs} known.args.state.new _
    {current} {tracked} (grind default_tactic)""",
        "returns-in_err-found-clause-assigned": f"""{end}
    (inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
        "returns-else-found-clause-assigned": f"{end} (inr (inl (grind default_tactic)))",
        "returns-then-not-at-clause-assigned": f"""{end}
    (inr (inr (known.in-Some.field-0, grind only (known.in_ok-found.is, known.in-Some.is),
        inl (grind only (known.at.ensures.value, known.if-not-at.is), (refl, known.end-state)))))""",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    use = f"from Prim.Native.Nat use ◌+◌\nfrom {module} use begin_targets, keep_target, skip_targets, end_targets\n"
    text = link.replace_once(lib.read_text(), needs, use + needs)
    for ending, proof in proofs.items():
        goal = f"parser-statement-repeat_assigned_target-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def assignment_scan(target, labels):
    source = (target / "src/parser/statement.rt").read_text()
    body = source.split("fn assignment_marker(", 1)[1].split("\n}", 1)[0]
    chain, rest = body.split("}", 1)
    cases = {}
    for branch, text, suffix in (("-then-chain", chain, ""), ("", rest, "-2")):
        markers = re.findall(r"TokenKind::(\w+)", text)
        if not markers or not set(markers) < set(labels):
            raise ValueError("unexpected assignment markers")
        test = "known.if-chain.is" if branch else "known.if-chain.is"
        other = f"grind only (rest.is, miss.value-is, {test})"
        for index in reversed(range(len(labels) - len(markers) - 1)):
            current = "rest" if index else "miss.matches!in_default" + ("-kind" if suffix else "") + ".is"
            other = f"""elim {current} [
      | inl way ↦ grind only (way.is, miss.value-is, {test})
      | inr rest ↦ {other} ]"""
        cases[branch] = f"""(elim known.matches!match-kind{suffix}.branch [
      | inl hit ↦ grind only (hit.matches!in-{markers[0]}{"-kind" if branch == "" else ""}.is, hit.value-is, {test})
      | inr miss ↦ {other} ])"""
    paths(target, "parser/statement", "assignment_marker", "fn assignment_marker(kind: TokenKind, chain: bool) -> bool",
          "AssignmentScan", "Flag", "assignment_marker_model", ("-then-chain",), ("chain", "kind"), evidence=cases)
    signature = "fn no_assignment_marker(state: &Parser, pos: usize, budget: usize, chain: bool) -> bool"
    ensure_model(target, "parser/statement", signature, "AssignmentScan", "Skip", ("state.now", "pos", "chain", "budget"))
    module = "Rattle.seedbed_python.specs.AssignmentScan"
    file = target / "proofs/Invariants.antt"
    old = """parser-statement-no_assignment_marker = record {
  loop-i = λ now. now.args.pos ≤ now.i;"""
    new = old[:-1] + " × TrackMarkers now.args.state.now now.args.pos now.args.chain now.i;"
    file.write_text(f"from {module} use Track as TrackMarkers\n" + link.replace_once(file.read_text(), old, new))
    args = "known.args.state.now known.args.pos known.args.chain"
    track = "known.loop-i.i known.loop-i.invariant.1"
    end = f"end_scan {args} known.args.budget _ {track} (grind default_tactic)"
    probe = "known.element-value.value, grind default_tactic"
    proofs = {
        "loop-i-init": f"(grind default_tactic, begin_scan {args})",
        "loop-i-preserved": f"""(grind default_tactic, skip_marker {args} known.loop-i.i known.i.result
    known.loop-i.invariant.1 known.element-value.value (grind default_tactic) (grind default_tactic)
    (grind only (known.assignment_marker.ensures.model, known.if-assignment_marker.is)) (grind default_tactic))""",
        "returns-then-budget-le600-clause-model": f"low {args} known.args.budget (grind default_tactic)",
        "returns-then-sub-gt32-clause-model": f"{end} (inr (inl (grind default_tactic)))",
        "returns-then-eq-clause-model": f"{end} (inr (inr ({probe}, inl (grind default_tactic))))",
        "returns-then-assignment_marker-clause-model": f"{end} (inr (inr ({probe}, inr (grind default_tactic))))",
        "returns-clause-model": f"{end} (inl (grind default_tactic))",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_scan, skip_marker, end_scan, low\n{needs}")
    for ending, proof in proofs.items():
        goal = f"parser-statement-no_assignment_marker-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def augmented_assignment(target):
    value = {}
    ready = """(next known.borrow-parse_augassign.new known.in-Some-found.field-0
              (grind only (known.parse_augassign-found.ensures.model, known.in_ok-found-2.is, known.in-Some-found.is)))"""
    for path, out in hit_outcomes("known.finish.ensures.model", hit="in-Some-found-2").items():
        out = out.replace("known.in_err-found.", "known.in_err-found-3.")
        value[path + "-3" if path else path] = f"""(known.borrow-parse_annotated_rhs.new,
            known.parse_annotated_rhs-found.result, known.parse_annotated_rhs-found.ensures.emission f {ready}, {out})"""
    operator = {}
    for path, out in hit_outcomes(value, repeat=True).items():
        operator["-else-found-2" if path == "-else-found" else path] = f"""(λ next. (known.borrow-parse_augassign.new,
            known.parse_augassign-found.result, known.parse_augassign-found.ensures.model, {out}))"""
    calls = child_call("parse_single_target", operator, "known.parse_single_target-found.ensures.single f ready")
    name = "augmented_assignment"
    paths(target, "parser/statement", name, pattern_signature(name).removeprefix("pub(super) "),
          "Augmented", "Augmented", "augmented_model", tuple(k for k in calls if k), MEMO_ARGS[:-1],
          recursive=True, label="assignment", evidence={k: f"(λ f ready. {v})" for k, v in calls.items()})


def annotated_target(target):
    tail = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    rename = {"-in_err-found": "-in_err-found-3", "-else-found": "-else-found-2"}
    for path, out in hit_outcomes(annotation_tail({"": "known.finish.ensures.model"}), hit="in-Some-found-2").items():
        out = out.replace("known.in_err-found.", "known.in_err-found-3.")
        tail[rename.get(path, path)] = f"""(λ _. inl (grind default_tactic, λ ready. (known.borrow-parse_expression.new,
            known.parse_expression-found.result, known.parse_expression-found.ensures.expr f ready.0, {out})))"""
    head = """(known.borrow-parenthesized_single_target.new, known.parenthesized_single_target-found.result,
        known.parenthesized_single_target-found.ensures.annotation f, """
    pick = head + """elim known.match-found.branch [
        | inl way ↦ inr (inl (way.in-Some.field-0, grind default_tactic, grind default_tactic, grind default_tactic))
        | inr way ↦ inr (inr (grind default_tactic, grind only (way.parse_single_subscript_attribute_target-found.ensures.final_target f,
            way.in_ok-found-2.is, way.found-is, way.state-is)))
      ])"""
    cases = {k: f"(known.match-found.state, Ok known.match-found.found, {pick}, {out})"
             for k, out in hit_outcomes(tail, hit="in-Some-found").items() if k != "-in_err-found"}
    for suffix in ("", "-2"):
        e = f"known.in_err-found{suffix}.field-0"
        child = "parse_single_subscript_attribute_target" if suffix else "parenthesized_single_target"
        first = ("""inr (inr (grind default_tactic, grind only (known.in_err-found-2.is,
            known.parse_single_subscript_attribute_target-found.ensures.final_target f)))""" if suffix else
                 f"inl ({e}, grind default_tactic, refl, refl)")
        cases["-in_err-found" + suffix] = f"""(known.borrow-{child}.new, Err {e}, {head}{first}),
            inl ({e}, refl, grind default_tactic, grind default_tactic))"""
    name = "annotated_target"
    paths(target, "parser/statement", name, native_atoms.signature(name), "AnnotatedTarget", "Target",
          "annotated_target_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
          label="assignment", evidence=expression_depth(cases))


def parameter_option(child, arg, entry, tail):
    field = arg.split("-", 1)[0]
    branch = f"-{field}" if arg != field else ""
    call = f"""known.borrow-{child}.new, known.{child}-{field}.result,
            known.{child}-{field}.ensures.edge ({entry})"""
    cases = {f"-in_err-{arg}": f"({call}, inl (known.in_err-{arg}.field-0, known.in_err-{arg}.is, refl, known.end-state))"}
    for suffix, term in tail.items():
        cases[suffix] = f"""({call}, inr (known.in_ok-{arg}.field-0, known.in_ok-{arg}.is,
            ((known.match-{arg}.value-field-0, known.match-{arg}.value-field-1),
             elim known.match-{arg}.branch [
               | inl way ↦ grind only (way.in-Some{branch}.is, way.value-field-0-is, way.value-field-1-is)
               | inr way ↦ grind only (way.in-None{branch}.is, way.value-field-0-is, way.value-field-1-is)
             ], {term})))"""
    return cases


def starred_parameters(target):
    finish = {"": "(known.node_range.result, known.node_range.ensures.model, known.finish.ensures.model)"}
    for name, child, tag in (("type_var_tuple", "parse_type_param_starred_default", "Tuple"),
                             ("param_spec", "parse_type_param_default", "Spec")):
        cases = {"-then-not-at": "(λ _. grind default_tactic)"}
        for path, proof in parameter_option(child, "found", "ready starts", finish).items():
            cases[path] = f"(λ ready. ((λ starts. {proof}), grind default_tactic))"
        paths(target, "parser/type_param", name, native_atoms.signature(name), "StarredParameter", tag,
              tag.lower() + "_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
              label="parameter", evidence=cases)


def type_parameter(target):
    finish = {"": "(known.node_range.result, known.node_range.ensures.model, known.finish.ensures.model)"}
    defaults = parameter_option("parse_type_param_default", "found-2", "allowed", finish)
    tails = {k: f"(λ allowed. {proof})" for k, proof in defaults.items()}
    bound = parameter_option("parse_type_param_bound", "found", "(ready (grind default_tactic)).0", tails)
    cases = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    cases.update({k: f"(λ ready. inl (grind default_tactic, {term}))" for k, term in bound.items()})
    name = "type_var"
    paths(target, "parser/type_param", name, native_atoms.signature(name), "TypeVariable", "Variable",
          "variable_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
          label="parameter", evidence=cases)

    children = ("type_var", "type_var_tuple", "param_spec")
    choice = native_choices.ordered(children, lambda child, tail: choice_evidence(
        child, tail, f"known.{child}-found.ensures.parameter"), "known.param_spec.ensures.parameter")
    cases = native_choices.descending(choice)
    name = "parse_type_param"
    paths(target, "parser/type_param", name, pattern_signature(name), "TypeVariable", "Parameter",
          "parameter_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
          label="parameter", evidence=cases)


def type_parameters(target):
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = """from ml.SeedbedPython.Types use Separated-comma_type_param-con as type_tag
from Rattle.seedbed_python.specs.IndexedItems use params as parameter_items
"""
    lib.write_text(link.replace_once(lib.read_text(), needs, imports + needs))
    loop = "known.repeat_separated-sequence.ensures.items type_tag refl parameter_items 0"
    outcomes = {}
    for suffix, tag, branch in (("-in_err-sequence", "Err", "in_err-sequence"), ("", "Ok", "in_ok-sequence")):
        end = "(grind default_tactic)" if suffix else """(known.optional-end.result,
            grind only (known.end-state, known.optional-end.ensures.model), grind default_tactic)"""
        outcomes[suffix] = f"""(known.first_item-start.result, {tag} known.{branch}.field-0,
          known.first_item-start.ensures.model, grind only (known.end-state, known.{branch}.is, {loop}), {end})"""
    items = child_call("parse_type_param", outcomes, "known.parse_type_param-found.ensures.parameter")
    group = native_edges.closed_evidence(True, "parse_type_param_seq", "parameters (ready (grind default_tactic))", child_call)
    for name, result, evidence in (("type_param_seq", "Sequence", items), ("type_params", "Parameters", group)):
        fn = "parse_" + name
        signature = pattern_signature(fn).replace("Step<NodeId>", "Step<Vec<NodeId>>")
        cases = native_choices.descending(evidence)
        paths(target, "parser/type_param", fn, signature, "TypeParameters", result, name + "_model",
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="parameters", evidence=cases)


TYPE_TEST = """(known.at_soft_keyword.result, known.at_soft_keyword.ensures.model,
        grind default_tactic, grind default_tactic, known.at_soft_keyword.ensures.bound)"""


def type_alias(target):
    store = """(known.borrow-store_name.new, {} known.{}-name.field-0,
        grind only (known.at.ensures.bound, known.if-not-at.is, known.parse_type_params-found.ensures.frame.0,
                    known.parse_expression-found.ensures.frame.0),
        grind only (known.{}-name.is, known.store_name-name.ensures.model), {})"""
    finish = {"-in_err-name": store.format("Err", "in_err", "in_err", "(refl, known.end-state)")}
    for path, tag, status, result in (("-in_err-type_params", "Err", "in_err", "(refl, known.end-state)"),
                                      ("", "Ok", "in_ok", "known.finish.ensures.model")):
        field = f"known.{status}-type_params"
        finish[path] = store.format("Ok", "in_ok", "in_ok", f"""(known.borrow-add_list.new, {tag} {field}.field-0,
          grind only (known.deref.ensures.value, {field}.is, known.add_list-type_params.ensures.model), {result})""")
    tails = {"-then-not-at-2": "λ _. inr (grind default_tactic)"}
    for path, outcome in hit_outcomes(finish, repeat=True).items():
        tails[path] = f"""λ next. inl (grind default_tactic, (known.borrow-parse_expression.new, known.parse_expression-found.result,
          known.parse_expression-found.ensures.expr (next (grind default_tactic)).0 (next (grind default_tactic)).1, {outcome}))"""
    calls = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    match = "elim known.match-found.branch [ | inl way ↦ grind default_tactic | inr way ↦ grind default_tactic ]"
    for path, tail in tails.items():
        calls[path] = f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            (known.match-found.value-field-0, known.match-found.value-field-1, {match}, {match}, {tail}))"""
    cases = {"-then-not-at": f"({TYPE_TEST}, λ _. grind default_tactic)"}
    for path, outcome in calls.items():
        cases[path] = f"""({TYPE_TEST}, λ ready. ((λ starts. (known.borrow-parse_type_params.new,
          known.parse_type_params-found.result, known.parse_type_params-found.ensures.parameters (ready starts).0,
          {outcome})), grind default_tactic))"""
    evidence = native_choices.descending(cases)
    name = "parse_type_alias"
    paths(target, "parser/statement", name, pattern_signature(name), "TypeAlias", "Alias", "alias_model",
          tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, label="alias", evidence=evidence)


def annotated_name(target):
    save = """(known.borrow-store_name.new, known.store_name-target.result,
            grind only (known.at.ensures.bound, known.if-not-at.is, known.parse_expression-found.ensures.frame.0,
              known.annotation_value-value.ensures.frame.0), known.store_name-target.ensures.model, {})"""
    finish = {"-in_err-target": save.format("grind default_tactic"),
              "": save.format("grind only (known.in_ok-target.is, known.finish.ensures.model)")}
    cases = {"-then-not-at": "(λ f _. grind default_tactic)"}
    child = "known.parse_expression-found.ensures.expr f (ready starts).0"
    for path, proof in child_call("parse_expression", annotation_tail(finish), child).items():
        cases[path] = f"(λ f ready. ((λ starts. {proof}), grind default_tactic))"
    name = "annotated_name"
    paths(target, "parser/statement", name, native_atoms.signature(name), "AnnotatedName", "Name",
          "annotated_name_model", tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True,
          label="assignment", evidence=cases)


def annotation_parts(target):
    name = "parenthesized_single_target"
    facts = native_edges.closed_evidence(True, "parse_single_target", "single f ready", child_call)
    paths(target, "parser/statement", name, pattern_signature(name).removeprefix("pub(super) "),
          "Annotation", "Group", "assignment_group", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, label="annotation", evidence=expression_depth(facts))

    name = "annotation_value"
    header = pattern_signature(name).removeprefix("pub(super) ")
    header = header.replace("Step<NodeId>", "Result<(Option<NodeId>, usize), ParseError>")
    read = """(inl (grind default_tactic, known.parse_annotated_rhs-found.result,
        known.parse_annotated_rhs-found.ensures.emission, grind default_tactic))"""
    cases = {"-then-not-at": "(inr (grind default_tactic))", "-in_err-found": read, "": read}
    paths(target, "parser/statement", name, header, "Annotation", "Value", "annotation_value",
          ("-then-not-at", "-in_err-found"), MEMO_ARGS[:-1], recursive=True, label="annotation", evidence=cases)


def single_targets(target):
    name = "single_target_group"
    child = "parse_single_target"
    facts = native_edges.closed_evidence(True, child, "single f ready", child_call)
    paths(target, "parser/target", name, pattern_signature(name).removeprefix("pub(super) "),
          "SingleTarget", "Group", "single_target_group_model", tuple(k for k in facts if k), MEMO_ARGS[:-1],
          recursive=True, label="single", evidence=expression_depth(facts))

    member = "parse_single_subscript_attribute_target"

    def attempt(end):
        return choice_evidence(member, end, f"known.{member}-found.ensures.final_target f")

    cases = attempt("")
    fallback = target_name("store_name", {"": f"known.{name}.ensures.single f"})
    cases.update({key: attempt(term)[""] for key, term in fallback.items()})
    paths(target, "parser/target", child, pattern_signature(child), "SingleTarget", "Single", "single_target_model",
          ("-in_err-budget", *(k for k in cases if k)), MEMO_ARGS[:-1], recursive=True, label="single",
          evidence=expression_depth(native_choices.descending(cases)))


def target_atoms(target):
    for name, child, result, proof in (
        ("parenthesized_target", "parse_target_with_star_atom", "StoredGroup", "store_group"),
        ("del_parenthesized", "parse_del_target", "DeletedGroup", "delete_group"),
    ):
        header = (pattern_signature(name).removeprefix("pub(super) ") if name == "parenthesized_target"
                  else native_atoms.signature(name))
        saved = native_edges.closed_evidence(True, child, "lookup ready", child_call)
        nested = native_edges.closed_evidence(True, child, "targets f ready", child_call)
        cases = {k: f"({term}, λ f. {nested[k]})" for k, term in saved.items()}
        paths(target, "parser/target", name, header, "TargetFinal", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="edge", evidence=cases)

    def attempt(child, fallback):
        label = "edge f" if child in {"parenthesized_target", "del_parenthesized"} else "display f"
        return choice_evidence(child, fallback, f"known.{child}-found.ensures.{label}")

    for name, result, proof, action, children in (
        ("parse_star_atom", "Star", "star_atom", "store_name", ("parenthesized_target", "tuple_target", "list_target")),
        ("parse_del_t_atom", "Delete", "delete_atom", "add_name", ("del_parenthesized", "del_tuple", "del_list")),
    ):
        order = native_choices.ordered(children, attempt, f"known.{children[-1]}.ensures.display f")
        facts = target_name(action, order)
        cases = native_choices.descending(facts)
        paths(target, "parser/target", name, pattern_signature(name), "TargetFinal", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, label="target_atom",
              evidence=expression_depth(cases))


def front_calls(first, label, rest, index=""):
    tail = {
        "-in_err-found-2": "inl (known.in_err-found-2.field-0, known.in_err-found-2.is, refl, refl)",
        "": """inr (elim known.match-found-2.branch [
              | inl way ↦ inr (way.in-Some-found.field-0, grind default_tactic, (way.seq_insert_in_front.result,
                  grind only (way.deref.ensures.value, way.seq_insert_in_front.ensures.model), grind default_tactic))
              | inr way ↦ inl (grind default_tactic, (way.singleton_seq.result,
                  way.singleton_seq.ensures.model, grind default_tactic))
            ])""",
    }
    finish = {"-then-not-at": "inr (grind default_tactic)"}
    for path, end in tail.items():
        call = f"known.{rest}-found"
        finish[path] = f"inl (grind default_tactic, ({call}.result, {call}.ensures.gather{index}, {end}))"
    return child_call(first, finish, f"known.{first}-found.ensures.{label}")


def match_subject(target):
    first = "parse_star_named_expression"
    rest = "parse_star_named_expressions"
    front = front_calls(first, "named", rest)
    branches = {}
    for path, child, result, after in (
        ("-in_err-found", first, "Err known.in_err-found.field-0",
         "inl (known.in_err-found.field-0, refl, refl, known.end-state)"),
        ("-else-found", first, "Ok None", "inr (inl (refl, grind default_tactic))"),
        ("-then-not-at", first, "Ok None", "inr (inl (refl, grind default_tactic))"),
        ("-in_err-found-2", rest, "Err known.in_err-found-2.field-0",
         "inl (known.in_err-found-2.field-0, refl, refl, known.end-state)"),
    ):
        branches[path] = f"(λ p pos. (known.borrow-{child}.new, {result}, {front[path]}, {after}))"
    hit = "record { value = known.match-found-2.value-field-0; end = known.match-found-2.value-field-1 }"
    for path, variant, ids, finish in (
        ("-in_err-elts", "err", "Err known.in_err-elts.field-0", "(refl, known.end-state)"),
        ("", "ok", "Ok known.in_ok-elts.field-0", "known.finish.ensures.model"),
    ):
        branches[path] = f"""(λ p pos. (known.borrow-{rest}.new, Ok (Some {hit}), {front[""]},
            inr (inr ({hit}, refl, λ v items.
              (known.args.pos, known.match-found-2.value-field-0, pos, items,
               (known.borrow-add_list.new, {ids},
                grind only (known.deref-2.ensures.value, known.in_{variant}-elts.is, known.add_list-elts.ensures.model),
                {finish}))))))"""
    choices = native_choices.descending(choice_evidence(
        "subject_tuple", "known.parse_named_expression.ensures.named", "known.subject_tuple-found.ensures.action"))
    for name, signature, result, proof, facts in (
        ("subject_tuple", native_atoms.signature("subject_tuple"), "Tuple", "subject_tuple_model", branches),
        ("parse_subject_expr", pattern_signature("parse_subject_expr"), "Subject", "subject_expr_model", choices),
    ):
        paths(target, "parser/pattern", name, signature, "MatchSubject", result, proof,
              tuple(k for k in facts if k), MEMO_ARGS[:-1], recursive=True, evidence=facts, label="action")


def sequence_front(target):
    for module, name, first, label, rest, result, proof in (
        ("expression", "tuple_items", "parse_star_named_expression", "named",
         "parse_star_named_expressions", "Items", "tuple_front"),
        ("pattern", "parse_open_sequence_pattern", "parse_maybe_star_pattern", "model level",
         "parse_maybe_sequence_pattern", "Open", "pattern_front"),
    ):
        cases = front_calls(first, label, rest, " level" if module == "pattern" else "")
        signature = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Vec<NodeId>>"
        if module == "pattern":
            signature = pattern_signature(name).replace("Step<NodeId>", "Step<Vec<NodeId>>")
            cases = native_choices.descending(cases)
        paths(target, f"parser/{module}", name, signature, "SequenceFront", result, proof,
              tuple(k for k in cases if k), MEMO_ARGS[:-1], recursive=True, evidence=cases, label="gather",
              domain=native_edges.PATTERN_LEVEL if module == "pattern" else None)


def import_names(target):
    loop = """(known.first_item-start.result, known.repeat_separated-sequence.result,
         known.first_item-start.ensures.model, known.repeat_separated-sequence.ensures.model, (grind default_tactic))"""
    for first, model, proof in (("parse_import_from_as_name", "Names", "names_model"),
                                ("parse_dotted_as_name", "Dotted", "dotted_names_model")):
        call = child_call(first, dict.fromkeys(("-in_err-sequence", ""), loop))
        evidence = {"-in_err-budget": "(grind default_tactic)"}
        for suffix, term in call.items():
            evidence[suffix] = f"(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, {term}))"
        fn = first + "s"
        signature = pattern_signature(fn).replace("Step<NodeId>", "Step<Vec<NodeId>>")
        paths(target, "parser/import", fn, signature, "ImportNames", model, proof,
              tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def import_statement(target):
    evidence = {
        "-in_err-budget": "(grind default_tactic)",
        "-then-not-at": "(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, inr (grind default_tactic)))",
    }
    store = {}
    for suffix, tag, branch, finish in (
        ("-in_err-list", "Err", "in_err-list", "(refl, known.end-state)"),
        ("", "Ok", "in_ok-list", "known.finish.ensures.model"),
    ):
        value = f"{tag} known.{branch}.field-0"
        store[suffix] = f"""(known.borrow-add_list.new, {value},
          change_list known.borrow-parse_dotted_as_names.new known.borrow-add_list.new known.deref.result.now
            known.in-Some.field-0.value known.add_list-list.result ({value})
            known.add_list-list.ensures.model known.deref.ensures.value known.{branch}.is, {finish})"""
    for suffix, term in child_call("parse_dotted_as_names", store).items():
        evidence[suffix] = f"""(grind default_tactic, λ _. (known.in_ok-budget.field-0,
        grind default_tactic, inl (grind default_tactic, {term})))"""
    fn = "parse_import_name"
    paths(target, "parser/import", fn, pattern_signature(fn), "ImportStatement", "Import", "import_statement",
          tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def import_star(target):
    head = """(inl (grind default_tactic,
        (known.node_range.result, known.add_node-node.result,
         known.node_range.ensures.model, known.add_node-node.ensures.model, """
    paths(target, "parser/import", "targets_star", "fn targets_star(state: &mut Parser, pos: usize) -> Step<Vec<NodeId>>",
          "ImportStar", "Star", "targets_star_model", ("-then-not-at", "-in_err-node"),
          ("state.old", "state.new", "pos"), evidence={
              "-then-not-at": "(inr (grind default_tactic))",
              "-in_err-node": head + "inl (known.in_err-node.field-0, known.in_err-node.is, refl))))",
              "": head + """inr (known.in_ok-node.field-0, known.in_ok-node.is,
         (known.singleton_seq.result, known.singleton_seq.ensures.model, grind default_tactic)))))""",
          })


def import_targets(target):
    first = "parse_import_from_as_names"
    plain = child_call(first, {"-then-at": "(grind default_tactic)", "": "(grind default_tactic)"})
    grouped = {"-then-not-at": "(inr (grind default_tactic))"}
    close = "(known.optional-after.result, known.optional-after.ensures.model, ({} (grind default_tactic)))"
    for suffix, term in child_call(first, {"-then-not-at-2": close.format("inr"), "": close.format("inl")}).items():
        grouped[suffix] = f"(inl (grind default_tactic, {term}))"
    targets = native_choices.evidence(("targets_parenthesised", "targets_plain", "targets_star"), choice_evidence)
    for fn, model, proof, evidence in (
        ("targets_plain", "Plain", "targets_plain_model", plain),
        ("targets_parenthesised", "Grouped", "targets_grouped_model", grouped),
        ("parse_import_from_targets", "Targets", "import_targets_model", targets),
    ):
        signature = pattern_signature(fn).replace("Step<NodeId>", "Step<Vec<NodeId>>")
        if fn != "parse_import_from_targets":
            signature = signature.removeprefix("pub(super) ")
        paths(target, "parser/import", fn, signature, "ImportTargets", model, proof, tuple(k for k in evidence if k),
              MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def declarations(target):
    child = """(grind default_tactic, λ _. inl (grind default_tactic,
      (known.borrow-gathered_names.new, known.gathered_names.result,
       known.gathered_names.ensures.model, {})))"""
    evidence = {
        "-in_err-descend": "(grind default_tactic)",
        "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
        "-in_err-gathered_names": child.format("grind only (known.in_err-gathered_names.is, known.end-state)"),
        "-else-gathered_names": child.format("grind default_tactic"),
        "": child.format("grind only (known.in_ok-gathered_names.is, known.in-Some.is, known.finish.ensures.model)"),
    }
    for kind in ("Global", "Nonlocal"):
        function = f"parse_{kind.lower()}_stmt"
        signature = pattern_signature(function).replace("source:", "_source:")
        paths(target, "parser/statement", function, signature, "Declarations", kind, f"{kind.lower()}_model",
              tuple(key for key in evidence if key), ("state.old", "state.new", "pos", "budget"), evidence=evidence)


def gathered_names(target):
    child = """(λ _. (known.node_range-first.result, known.singleton_range.result,
    known.repeat_name-sequence.result, known.node_range-first.ensures.model,
    known.singleton_range.ensures.model, known.repeat_name-sequence.ensures.model,
    (known.borrow-push_identifiers.new, known.push_identifiers-list.result, known.deref.result.now,
     known.deref.ensures.value, known.push_identifiers-list.ensures.model,
     known.end-state, {})), λ absent. absurd (grind default_tactic))"""
    signature = "fn gathered_names(state: &mut Parser, pos: usize) -> Result<Option<GatheredNames>, ParseError>"
    paths(target, "parser/statement", "gathered_names", signature, "GatherNames", "Gather", "gather_model",
          ("-then-not-at", "-in_err-list"), ("state.old", "state.new", "pos"), evidence={
              "-then-not-at": "(λ seen. absurd (grind default_tactic), λ _. (refl, known.end-state))",
              "-in_err-list": child.format("grind only known.in_err-list.is"),
              "": child.format("grind only known.in_ok-list.is"),
          })


def repeat_name(target):
    module = "Rattle.seedbed_python.specs.RepeatName"
    signature = "fn repeat_name(state: &Parser, sequence: NameSequence) -> NameSequence"
    ensure_model(target, "parser/statement", signature, "RepeatName", "Repeat", ("state.now", "sequence"))
    file = target / "proofs/Invariants.antt"
    old = """parser-statement-repeat_name = record {
  loop-state = λ _. Unit {0};"""
    new = """parser-statement-repeat_name = record {
  loop-state = λ now. TrackNames now.args.state.now now.args.sequence now.sequence;"""
    file.write_text(f"from {module} use Track as TrackNames\n" + link.replace_once(file.read_text(), old, new))
    inputs = "known.args.state.now known.args.sequence"
    track = f"""{inputs}
    (record {{ items = known.loop-state.sequence-items; end = known.loop-state.sequence-end }})
    known.loop-state.invariant"""
    proofs = {
        "loop-state-init": f"begin_names {inputs}",
        "loop-state-preserved": f"""keep_names {track}
    (grind default_tactic) (grind default_tactic) known.node_range-range.result
    known.node_range-range.ensures.model
    known.borrow-push.new _ (grind default_tactic) (grind default_tactic)
    (grind only (known.ranges-loop-state.sequence-items-facts.0, known.wide_words.address_space))""",
        "returns-then-not-at-clause-model": f"end_names {track} (grind default_tactic)",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_names, keep_names, end_names\n{needs}")
    for ending, proof in proofs.items():
        goal = f"parser-statement-repeat_name-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def skip_dots(target):
    signature = "fn skip_dots(state: &Parser, pos: usize, count: usize) -> Result<(usize, usize), ParseError>"
    ensure_model(target, "parser/import", signature, "SkipDots", "Skip", ("state.now", "pos", "count"))
    module = "Rattle.seedbed_python.specs.SkipDots"
    file = target / "proofs/Invariants.antt"
    old = """parser-import-skip_dots = record {
  loop-state = λ _. Unit {0};"""
    new = """parser-import-skip_dots = record {
  loop-state = λ now. TrackDots now.args.state.now now.args.pos now.args.count now.at_pos now.dots;"""
    file.write_text(f"from {module} use Track as TrackDots\n" + link.replace_once(file.read_text(), old, new))
    inputs = "known.args.state.now known.args.pos known.args.count"
    track = f"{inputs}\n    known.loop-state.at_pos known.loop-state.dots known.loop-state.invariant"
    step = f"""{track}
    known.if-at.width (elim known.if-at.branch [
      | inl way ↦ inl (grind only (known.at.ensures.value, way.if-at.is), way.width-is)
      | inr way ↦ inr (grind only (known.at.ensures.value, way.if-at.is),
          grind only (way.at-else-at.ensures.value, way.if-at-else-at.is), way.width-is)
    ])"""
    proofs = {
        "loop-state-init": f"begin_dots {inputs}",
        "loop-state-preserved": f"""keep_dots {step} known.at_pos.result known.in-Some.field-0
    (known.at_pos.is, grind only (known.checked_add.ensures.value, known.in-Some.is),
        grind only (known.checked_add.ensures.value, known.in-Some.is, known.target-width, known.wide_words.address_space))""",
        "returns-else-at-clause-model": f"end_dots {track} (grind default_tactic) (grind default_tactic)",
        "returns-in-None-clause-model": f"""too_many {step}
    (grind only (known.checked_add.ensures.value, known.in-None.is, known.target-width, known.wide_words.address_space))""",
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_dots, keep_dots, end_dots, too_many\n{needs}")
    for ending, proof in proofs.items():
        goal = f"parser-import-skip_dots-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def relative_targets(named):
    hit = "in-Some-found" if named else "in-Some"
    store = {}
    for suffix, tag, branch in (
        ("-in_err-names", "Err", "in_err-names"), ("-in_err-level_of", "Ok", "in_ok-names"), ("", "Ok", "in_ok-names")
    ):
        value = f"{tag} known.{branch}.field-0"
        after = "(refl, known.end-state)"
        if tag == "Ok":
            level = "Err known.in_err-level_of.field-0" if suffix else "Ok known.in_ok-level_of.field-0"
            end = after if suffix else "known.finish.ensures.model"
            result = "in_err-level_of" if suffix else "in_ok-level_of"
            after = f"""({level}, subst (ReadLevel known.in_ok-after_dots.field-0.1)
              known.{result}.is known.level_of.ensures.model, {end})"""
            if named:
                after = f"(known.node_text_range.result, known.node_text_range.ensures.model, {after})"
        store[suffix] = f"""(known.borrow-add_list.new, {value},
          change_list known.borrow-parse_import_from_targets.new known.borrow-add_list.new known.deref.result.now
            known.{hit}.field-0.value known.add_list-names.result ({value})
            known.add_list-names.ensures.model known.deref.ensures.value known.{branch}.is, {after})"""
    cases = {}
    for suffix, term in child_call("parse_import_from_targets", store).items():
        if named:
            term = term.replace("known.in_err-found.", "known.in_err-found-2.").replace("known.in-Some.", "known.in-Some-found.")
            if suffix in ("-in_err-found", "-else-found"):
                suffix += "-2"
        cases[suffix] = f"inl (grind default_tactic, {term})"
    return cases


def relative_prefix(cases):
    start = "(inl (grind default_tactic, ("
    proof = "grind only (known.skip_dots-after_dots.ensures.model, known.{}-after_dots.is)"
    evidence = {
        "-then-not-at": "(inr (grind default_tactic))",
        "-in_err-after_dots": start + "Err known.in_err-after_dots.field-0, " + proof.format("in_err") + ", (refl, known.end-state))))",
    }
    for suffix, term in cases.items():
        evidence[suffix] = start + "Ok known.in_ok-after_dots.field-0, " + proof.format("in_ok") + f", {term})))"
    return evidence


def named_import(target):
    cases = {"-then-not-at-2": "inr (grind default_tactic)", **relative_targets(True)}
    evidence = relative_prefix(child_call("parse_dotted_name", cases))
    fn = "import_from_module"
    paths(target, "parser/import", fn, pattern_signature(fn).removeprefix("pub(super) "), "FromImport", "Module",
          "named_model", tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def relative_import(target):
    cases = {"-then-not-at-2": """(elim known.after-if-after_dots-add-2.branch [
        | inl empty ↦ inl (empty.if-after_dots-add.is, grind default_tactic)
        | inr other ↦ inr (other.if-after_dots-add.is, inr (grind default_tactic))
    ])"""}
    for suffix, term in relative_targets(False).items():
        cases[suffix] = f"inr (known.if-after_dots-add.is, {term})"
    evidence = relative_prefix(cases)
    signature = "fn import_from_dots(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
    paths(target, "parser/import", "import_from_dots", signature, "FromImport", "Relative", "relative_model",
          tuple(k for k in evidence if k), MEMO_ARGS[:-1], recursive=True, evidence=evidence)


def import_level(target):
    paths(target, "parser/import", "level_of", "fn level_of(count: usize) -> Result<u32, ParseError>",
          "ImportLevel", "Read", "level_model", ("-else-try_from",), ("count",))
    lib = target / "proofs/Lib.antt"
    use = "from Rattle.seedbed_python.specs.ImportLevel use level_model"
    lib.write_text(link.replace_once(lib.read_text(), use, use + ", Read as ReadLevel"))


def lambda_param(target):
    pair = ("state.old", "state.new", "pos")
    annotated = """pub(super) fn add_annotated_arg(
    state: &mut Parser,
    pos: usize,
    annotation: Option<NodeId>,
    end: usize,
) -> Step<NodeId>"""
    simple = "pub(super) fn add_arg(state: &mut Parser, pos: usize) -> Step<NodeId>"
    for fn, signature, model, proof, args in (
        ("add_arg", simple, "Add", "add_arg_model", pair),
        ("add_annotated_arg", annotated, "Annotated", "annotated_model", (*pair, "annotation", "end")),
    ):
        paths(target, "parser/action", fn, signature, "LambdaParam", model, proof, (), args, recursive=True,
              witnesses=("node_range-name.result", "node_range-name.ensures.model"), evidence="known.finish.ensures.model")
    fn = "parse_lambda_param"
    signature = pattern_signature(fn).replace("source:", "_source:")
    paths(target, "parser/lambda", fn, signature, "LambdaParam", "Param", "param_model",
          ("-in_err-descend", "-then-not-at"), (*pair, "budget"), evidence={
              "-in_err-descend": "(grind default_tactic)",
              "-then-not-at": "(grind default_tactic, λ _. inr (grind default_tactic))",
              "": "(grind default_tactic, λ _. inl (grind default_tactic, known.add_arg.ensures.model))",
          })


def lambda_slash(target):
    file = "parser/lambda"
    module = "LambdaSlash"
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    child = "slash_no_default_then"
    signature = pattern_signature(child).removeprefix("pub(super) ").replace("\n)", "\n    follow: Follow,\n)")
    signature = signature.replace("Step<NodeId>", "Step<Vec<NodeId>>")
    prefix = """(grind default_tactic) known.repeat_param_no_default-plain.ensures.model known.end-state """
    failed = "(inl (known.in_err-plain.field-0, known.in_err-plain.is, refl))"
    success = "(inr (known.in_ok-plain.field-0, known.in_ok-plain.is, {}))"
    skipped = success.format("grind default_tactic")
    checked = success.format("""(grind default_tactic, λ _. (grind default_tactic, λ _. (grind default_tactic,
        (known.follows.result, known.follows.ensures.model, grind default_tactic, grind default_tactic))))""")
    paths(target, file, child, signature, module, "Then", "then_model",
          ("-in_err-plain", "-then-not-at", "-then-not-follows"), (*args, "follow"), recursive=True,
          witnesses=("new.result", "borrow-repeat_param_no_default.new", "repeat_param_no_default-plain.result"),
          evidence={"-in_err-plain": prefix + failed, "-then-not-at": prefix + skipped,
                    "-then-not-follows": prefix + checked, "": prefix + checked})
    comma = "(known.slash_no_default_then-found.ensures.model model.seedbed_python-parser-lambda-Follow-comma-con refl)"
    colon = "(known.slash_no_default_then.ensures.model model.Follow-colon-con refl)"
    branches = native_choices.descending(choice_evidence(child, colon, comma))
    fn = "parse_lambda_slash_no_default"
    paths(target, file, fn, pattern_signature(fn).replace("Step<NodeId>", "Step<Vec<NodeId>>"),
          module, "Slash", "slash_model", tuple(k for k in branches if k), args, recursive=True, evidence=branches)


def lambda_follow(target):
    file = "parser/lambda"
    module = "LambdaFollow"
    paths(target, file, "width", "fn width(self) -> usize", module, "Width", "width_model", (), ("self",),
          owner="Follow", evidence="""(elim known.match-self.branch [
        | inl way ↦ (_, way.in-Comma.is, way.value-is)
        | inr way ↦ (_, way.in-Colon.is, way.value-is) ])""")
    args = ("source.now", "state.old", "state.new", "pos", "budget")
    signature = pattern_signature("param_then").removeprefix("pub(super) ").replace("\n)", "\n    follow: Follow,\n)")
    checked = "(known.follows.result, known.follows.ensures.model, grind default_tactic, grind default_tactic)"
    call = child_call("parse_lambda_param", dict.fromkeys(("-then-not-follows", ""), checked),
                      "(λ src s p d _ same pos n. known.parse_lambda_param-found.ensures.model src s p d same pos n)")
    paths(target, file, "param_then", signature, module, "Then", "param_then_model",
          tuple(k for k in call if k), (*args, "follow"), recursive=True, evidence=call)
    comma = "(known.param_then-found.ensures.model model.seedbed_python-parser-lambda-Follow-comma-con refl)"
    colon = "(known.param_then.ensures.model model.Follow-colon-con refl)"
    plain = choice_evidence("param_then", colon, comma)
    kwds = {"-then-not-at": "inr (grind default_tactic)",
            "": "inl (grind default_tactic, known.parse_lambda_param_no_default.ensures.model)"}
    for fn, model, proof, branches in (
        ("parse_lambda_param_no_default", "Plain", "plain_model", plain),
        ("parse_lambda_kwds", "Kwds", "kwds_model", kwds),
    ):
        evidence = {"-in_err-budget": "(grind default_tactic)"}
        for suffix, term in branches.items():
            evidence[suffix] = f"(grind default_tactic, λ _. (known.in_ok-budget.field-0, grind default_tactic, {term}))"
        paths(target, file, fn, pattern_signature(fn), module, model, proof, tuple(k for k in evidence if k),
              args, recursive=True, evidence=evidence)


def wildcard(target):
    signature = pattern_signature("parse_wildcard_pattern")
    cases = """(grind default_tactic, λ _.
        (known.at_soft_keyword.result, known.at_soft_keyword.ensures.model,
         known.at_soft_keyword.ensures.bound, {}, grind default_tactic))"""
    paths(target, "parser/pattern", "parse_wildcard_pattern", signature, "Wildcard", "Exact", "wildcard_model",
          ("-in_err-descend", "-then-at"), ("source.now", "state.old", "state.new", "pos", "budget"),
          evidence={"-in_err-descend": "(grind default_tactic)",
                    "-then-at": cases.format("grind default_tactic"),
                    "": cases.format("(λ _. known.finish.ensures.model)")})


def match_start(target):
    child = """(grind default_tactic, λ _. (known.at_soft_keyword.result,
        known.at_soft_keyword.ensures.model, grind default_tactic, grind default_tactic))"""
    evidence = dict.fromkeys(("", "-then-not-at_soft_keyword", "-in_err-found", "-else-found",
                              "-then-not-at", "-in_err-cases", "-then-not-at-2", "-in_err-cases_list"), child)
    evidence["-in_err-budget"] = "(grind default_tactic)"
    paths(target, "parser/pattern", "parse_match_stmt", pattern_signature("parse_match_stmt"),
          "MatchStart", "Checked", "match_start_model", tuple(key for key in evidence if key), MEMO_ARGS[:-1],
          recursive=True, evidence=evidence)


def constants(target):
    pair = ("state.old", "state.new")
    paths(target, "parser/action", "push_constant",
          "fn push_constant(state: &mut Parser, value: Literal, pos: usize) -> Step<NodeId>",
          "Constants", "Push", "push_literal", ("-in_err-node",), (*pair, "value", "pos"), recursive=True,
          witnesses=("borrow-push.new", "push-node.result", "push-node.ensures.model"),
          evidence="(grind default_tactic) (grind default_tactic)")
    paths(target, "parser/action", "add_constant",
          "pub(super) fn add_constant(state: &mut Parser, literal: LiteralKind, pos: usize) -> Step<NodeId>",
          "Constants", "Add", "add_literal", (), (*pair, "literal", "pos"), recursive=True,
          witnesses=("node_range-range.result", "node_range-range.ensures.model"),
          evidence="known.push_constant.ensures.model")
    paths(target, "parser/pattern", "constant_singleton",
          "fn constant_singleton(state: &mut Parser, pos: usize, which: Singleton) -> Step<NodeId>",
          "Constants", "Constant", "constant_model", ("-then-not-at",), (*pair, "pos", "which"),
          witnesses=("singleton_token.result", "singleton_token.ensures.value"),
          evidence={"-then-not-at": "(inr (grind default_tactic))",
                    "": """(inl (grind default_tactic,
        (known.singleton_kind.result, grind default_tactic, known.singleton_kind.ensures.value,
         known.add_constant.ensures.model)))"""})


def comments(target):
    paths(target, "lexer/cursor", "scan_comment", "pub(crate) fn scan_comment(source: &[u8], start: usize) -> usize",
          "Comments", "Scan", "scan_model", (), ("source.now", "start"))
    paths(target, "lexer", "lex_comment", "fn lex_comment(source: &[u8], state: &mut Lexer)",
          "Comments", "Checked", "lex_comment_model", (), ("source.now", "state.old", "state.new"), unit=True,
          witnesses=("scan_comment-end.result", "borrow-push.new", "requires",
                     "scan_comment-end.ensures.model", "push.ensures.model"))


def newlines(target):
    paths(target, "lexer/cursor", "scan_blanks",
          "pub(crate) fn scan_blanks(source: &[u8], start: usize) -> Result<usize, LexError>",
          "Blanks", "Scan", "blanks_model", ("-in_err-pos",), ("source.now", "start"),
          evidence={"": "(lexer-cursor-scan_blanks-returns known)", "-in_err-pos": "(grind default_tactic)"})
    paths(target, "lexer/cursor", "line_end_width", "pub(crate) fn line_end_width(source: &[u8], pos: usize) -> usize",
          "Newlines", "Width", "line_width", ("-then-byte_at-eq10", "-then-is_line_end"), ("source.now", "pos"))
    paths(target, "lexer", "lex_newline", "fn lex_newline(source: &[u8], state: &mut Lexer)",
          "Newlines", "Checked", "lex_newline_model", (), ("source.now", "state.old", "state.new"), unit=True,
          witnesses=("line_end_width.result", "end.result", "after-if-depth-eq0.kind", "borrow-push.new",
                     "line_end_width.ensures.model", "push.ensures.model"))


def lex_text(target):
    signature = "pub(crate) fn lex_text(source: &[u8], state: &mut Lexer, context: Context) -> Result<(), LexError>"
    gates = (("closes", "lex_string_end"), ("opens_field", "open_field"), ("closes_spec", "close_field"))
    evidence = {}
    missed = []

    def path(term):
        for gate in reversed(missed):
            term = f"inr ({gate},\n        {term})"
        return f"({term})"

    for test, call in gates:
        gate = f"grind only (known.if-{test}.is, known.{test}.ensures.value)"
        evidence[f"-then-{test}"] = path(f"inl ({gate}, known.{call}.ensures.model)")
        missed.append(gate)
    for suffix, result, after in (
        ("-in_err-end", "err", "(known.end-state, refl)"),
        ("-then-end-pos", "ok", "inl (grind default_tactic, known.end-state, refl)"),
        ("", "ok", """inr (grind default_tactic,
            grind only (known.emit.ensures.model, known.middle_kind.ensures.value), refl)"""),
    ):
        match = f"known.in_{result}-end"
        evidence[suffix] = path(f"""(known.scan_text-end.result, known.scan_text-end.ensures.model,
         {result.title()} {match}.field-0, {match}.is, {after})""")
    paths(target, "lexer/interpolated_string", "lex_text", signature, "LexText", "Lex", "lex_text_model",
          tuple(k for k in evidence if k), ("source.now", "state.old", "state.new", "context"),
          recursive=True, evidence=evidence)


def scan_text(target):
    module = "Rattle.seedbed_python.specs.TextScan"
    invariant = target / "proofs/Invariants.antt"
    bound = "now.args.start ≤ now.pos"
    native = " ×\n      interpolated.Prefix"
    old = bound + native
    new = f"({bound} ×\n      WalkText now.source.now now.start now.context now.pos now.named){native}"
    invariant.write_text(f"from {module} use Walk as WalkText\n" + link.replace_once(invariant.read_text(), old, new))
    signature = "fn scan_text(source: &[u8], start: usize, context: Context) -> Result<usize, LexError>"
    current = "known.loop-pos.pos known.loop-pos.named"
    stop = "grind only (known.if-text_stops.is, known.text_stops.ensures.model)"
    step = f"""(grind default_tactic, {stop},
        grind only (known.in_ok-pos.is, known.skip_text_character-pos.ensures.model))"""
    paths(target, "lexer/interpolated_string", "scan_text", signature, "TextScan", "Scan", "end_text",
          ("-then-text_stops", "-in_err-pos"), ("source.now", "start", "context"),
          witnesses=("loop-pos.pos", "loop-pos.named", "loop-pos.invariant.0.1"), evidence={
              "-then-text_stops": f"(inr (inl (grind default_tactic, {stop}, refl)))",
              "-in_err-pos": f"""(inr (inr (known.in_err-pos.field-0, (grind default_tactic, {stop},
        grind only (known.in_err-pos.is, known.skip_text_character-pos.ensures.model)), refl)))""",
              "": "(inl (grind default_tactic, known.unterminated.result, known.unterminated.ensures.model, refl))",
          })
    inputs = "known.args.source.now known.args.start known.args.context"
    init = f"begin_text {inputs}"
    more = f"more_text {inputs} {current} known.in_ok-pos.field-0 known.loop-pos.invariant.0.1 {step}"
    scanner_invariants(target, "lexer-interpolated_string-scan_text", module, "text", init, more)


def text_characters(target):
    file = "lexer/interpolated_string"
    paths(target, file, "line_end_error", "fn line_end_error(pos: usize, context: Context) -> LexError",
          "TextCharacter", "Line", "line_error_model", (), ("pos", "context"))
    paths(target, file, "skip_doubled_brace",
          "fn skip_doubled_brace(source: &[u8], pos: usize, context: Context) -> Result<usize, LexError>",
          "TextCharacter", "Doubled", "doubled_model", (), ("source.now", "pos", "context"),
          witnesses=("requires.0",), evidence="(grind default_tactic) (grind default_tactic)")
    signature = """fn skip_text_character(
    source: &[u8],
    pos: usize,
    context: Context,
    named: bool,
) -> Result<(usize, bool), LexError>"""
    brace = """inl (grind default_tactic, known.skip_doubled_brace-end.result,
        known.skip_doubled_brace-end.ensures.model, grind default_tactic)"""
    char = """inr (grind default_tactic, (known.character_end-end.result,
        known.character_end-end.ensures.model, grind default_tactic))"""
    line = """inl (grind default_tactic, known.line_end_error.result, known.line_end_error.ensures.model, refl)"""

    def ordinary(case):
        return f"""inr (grind default_tactic, inr (grind default_tactic,
        known.is_line_end.result, known.is_line_end.ensures.model, {case}))"""

    evidence = {
        "-then-named": "inl (grind default_tactic)",
        "-then-byte-eq125": brace, "-in_err-end": brace,
        "-then-byte-eq92": "inr (grind default_tactic, inl (grind default_tactic, known.skip_escape.ensures.model))",
        "-then-not-triple": ordinary(line), "-in_err-end-2": ordinary(char), "": ordinary(char),
    }
    for path, term in evidence.items():
        if path != "-then-named":
            term = f"inr (grind default_tactic, {term})"
        evidence[path] = f"(known.requires, known.element-source.is) (grind default_tactic) ({term})"
    paths(target, file, "skip_text_character", signature, "TextCharacter", "Skip", "text_character_model",
          tuple(k for k in evidence if k), ("source.now", "pos", "context", "named"),
          witnesses=("element-source.value",), evidence=evidence)


def skip_escape(target):
    signature = """fn skip_escape(
    source: &[u8],
    pos: usize,
    context: Context,
    named: bool,
) -> Result<(usize, bool), LexError>"""
    char = """inr (grind default_tactic, inr (grind default_tactic,
        (known.character_end-end.result, grind only (known.next.is, known.character_end-end.ensures.model),
         grind default_tactic)))"""
    evidence = {
        "-then-next-len": "inl (grind default_tactic)",
        "-then-escaped-eq125": "inl (grind default_tactic)",
        "-then-byte_at-eq123": "inr (grind default_tactic, inl (grind default_tactic))",
        "-in_err-end": char, "": char,
    }
    for path in evidence:
        term = evidence[path]
        if path != "-then-next-len":
            term = f"inr (known.element-source.value, (grind default_tactic, grind default_tactic), {term})"
        evidence[path] = f"(grind default_tactic) ({term})"
    paths(target, "lexer/interpolated_string", "skip_escape", signature, "TextEscape", "Escape", "escape_model",
          tuple(k for k in evidence if k), ("source.now", "pos", "context", "named"), evidence=evidence)


def lex_string_end(target):
    signature = "fn lex_string_end(state: &mut Lexer, context: Context) -> Result<(), LexError>"
    paths(target, "lexer/interpolated_string", "lex_string_end", signature,
          "QuoteEnd", "End", "quote_end_model", (), ("state.old", "state.new", "context"), recursive=True,
          evidence="""(elim known.match-part.branch [
        | inl hit ↦ inl (hit.in-Text.is, (hit.borrow-emit.new,
            grind only (hit.emit.ensures.model, hit.end_kind.ensures.value, hit.end.is, hit.if-triple.branch),
            hit.drop_context.ensures.value, hit.value-is))
        | inr miss ↦ inr (grind only miss, miss.end-state, miss.value-is)
    ])""")


def text_stops(target):
    signature = "fn text_stops(source: &[u8], pos: usize, context: Context, named: bool) -> bool"
    paths(target, "lexer/interpolated_string", "text_stops", signature,
          "TextStops", "Stops", "text_stops_model", (), ("source.now", "pos", "context", "named"),
          evidence="""(grind only (known.requires, known.ranges.source-length, known.wide_words.address_space))
    (grind default_tactic)""")


def lex_quoted(target):
    signature = """fn lex_quoted(
    source: &[u8],
    state: &mut Lexer,
    quote_at: usize,
    prefix: u8,
) -> Result<(), LexError>"""
    paths(target, "lexer", "lex_quoted", signature, "Quoted", "Lex", "quoted_model",
          ("-else-interpolation", "-in_err-end"), ("source.now", "state.old", "state.new", "quote_at", "prefix"),
          witnesses=("interpolation-kind.result", "interpolation-kind.ensures.model"), evidence={
              "-else-interpolation": """(None, known.in-None.is,
        (known.lex_string-end.result, known.lex_string-end.ensures.model, Ok known.in_ok-end.field-0, known.in_ok-end.is,
         (known.emit.ensures.model, refl, grind only known.emit.ensures.value)))""",
              "-in_err-end": """(None, known.in-None.is,
        (known.lex_string-end.result, known.lex_string-end.ensures.model, Err known.in_err-end.field-0,
         known.in_err-end.is, (known.end-state, refl)))""",
              "": "(Some known.in-Some.field-0, known.in-Some.is, known.lex_string_start.ensures.model)",
          })


def lex_string_start(target):
    signature = """pub(crate) fn lex_string_start(
    source: &[u8],
    state: &mut Lexer,
    quote_at: usize,
    interpolation: Interpolation,
    raw: bool,
) -> Result<(), LexError>"""
    paths(target, "lexer/interpolated_string", "lex_string_start", signature,
          "QuoteStart", "Start", "quote_start_model", ("-then-context_levels-ge149",),
          ("source.now", "state.old", "state.new", "quote_at", "interpolation", "raw"), recursive=True, evidence={
              "-then-context_levels-ge149": "(inl (grind default_tactic, grind default_tactic, refl))",
              "": """(inr (grind default_tactic, (refl, grind default_tactic),
        known.element-source.value, (grind default_tactic, known.element-source.is),
        known.after-if-byte_at-quote.triple, grind default_tactic,
        known.borrow-save_context.new, known.save_context.ensures.model,
        grind only (known.emit.ensures.model, known.start_kind.ensures.value, known.if-triple.branch)))""",
          })


def lex_string(target):
    signature = """pub(crate) fn lex_string(
    source: &[u8],
    start: usize,
    quote_at: usize,
    prefix: u8,
) -> Result<usize, LexError>"""
    paths(target, "lexer/string", "lex_string", signature, "StringRead", "Lex", "lex_string_model",
          ("-else-literal",), ("source.now", "start", "quote_at", "prefix"), recursive=True,
          witnesses=("literal-kind.result", "literal-kind.ensures.model"), evidence={
              "-else-literal": "(None, known.in-None.is, refl)",
              "": """(Some known.in-Some.field-0, known.in-Some.is,
        (known.element-source.value, (grind default_tactic, known.element-source.is), grind default_tactic,
        elim known.after-if-byte_at-quote.branch [
        | inl triple ↦ inl (grind default_tactic, grind only (triple.value-is, triple.scan_triple.ensures.model))
        | inr single ↦ inr (grind default_tactic, grind only (single.value-is, single.scan_single.ensures.model))
        ]))""",
          })


def scan_single(target):
    step = """known.element-source-2.value, (grind default_tactic, known.element-source-2.is),
        grind only known.if-byte-quote.is, grind only (known.if-is_line_end.is, known.is_line_end.ensures.model)"""
    scan_quoted(target, "single", 1, step, {
        "-then-byte-quote": """(inr (inl ((grind default_tactic, grind default_tactic),
        grind default_tactic, refl)))""",
        "-then-is_line_end": f"""(inr (inr (inl ({step}, grind default_tactic))))""",
        "-in_err-pos": f"""(inr (inr (inr (known.in_err-pos.field-0, refl, ({step},
        grind only (known.in_err-pos.is, known.skip_character-pos.ensures.model))))))""",
    })


def plain_block(target):
    module = "Rattle.seedbed_python.specs.PlainBlock"
    invariant = target / "proofs/Invariants.antt"
    old = "now.i ≤ 16"
    new = f"({old} × PlainWalk now.source.now now.args.pos now.args.quote now.plain now.i)"
    invariant.write_text(f"from {module} use Walk as PlainWalk\n" + link.replace_once(invariant.read_text(), old, new))
    signature = "fn plain_block(source: &[u8], pos: usize, quote: u8) -> bool"
    args = ("source.now", "pos", "quote")
    paths(target, "lexer/string", "plain_block", signature, "PlainBlock", "Plain", "end_plain", (), args,
          witnesses=("loop-i.plain", "loop-i.i", "loop-i.invariant.0.1"),
          evidence="(grind default_tactic) (grind default_tactic)")
    inputs = " ".join(f"known.args.{arg}" for arg in args)
    more = f"""more_plain {inputs} known.loop-i.plain known.loop-i.i known.element-source.value _ _
        known.loop-i.invariant.0.1 (grind default_tactic) (grind default_tactic) (grind default_tactic)
        known.element-source.is (grind default_tactic) (grind default_tactic)"""
    scanner_invariants(target, "lexer-string-plain_block", module, "plain", f"begin_plain {inputs}", more, loop="loop-i")


def triple_block(target):
    signature = "fn triple_block(source: &[u8], pos: usize, quote: u8, window: usize) -> (usize, bool)"
    paths(target, "lexer/string", "triple_block", signature, "TripleBlock", "Blocked", "blocked",
          ("-then-sub-lt16",), ("source.now", "pos", "quote", "window"), evidence={
              "-then-sub-lt16": "(known.requires, inl (grind default_tactic, grind default_tactic, grind default_tactic))",
              "": """(known.requires, inr (grind default_tactic, grind default_tactic, grind default_tactic,
        grind default_tactic, known.plain_block.ensures.model))""",
          })


def scan_triple(target):
    module = "Rattle.seedbed_python.specs.TripleQuote"
    invariant = target / "proofs/Invariants.antt"
    old = "now.args.quote_at + 3 ≤ now.pos"
    new = f"({old} ×\n      WalkTriple now.source.now now.quote_at now.kind now.quote now.pos now.window)"
    invariant.write_text(f"from {module} use Walk as WalkTriple\n" + link.replace_once(invariant.read_text(), old, new))
    test = """(known.element-source-2.value, (grind default_tactic, known.element-source-2.is),
        grind default_tactic, grind default_tactic)"""
    block = "known.triple_block-next.result.0"
    settle = "settled known.args.source.now known.loop-pos.pos known.element-source.value known.loop-pos.window _"
    stopped, moved = (f"({settle} {value} (grind only (known.if-plain.is)) known.triple_block-next.ensures.model)"
                      for value in ("false", "true"))
    endings = {
        "-then-byte_at-quote": f"(inr ({block}, {stopped}, inl ({test}, refl)))",
        "-in_err-pos": f"""(inr ({block}, {stopped}, inr (known.in_err-pos.field-0, refl, ({test},
        grind only (known.in_err-pos.is, known.skip_character-pos.ensures.model)))))""",
        "": "(inl (grind default_tactic, grind default_tactic))",
    }
    signature = "fn scan_triple(source: &[u8], quote_at: usize, kind: Literal) -> Result<usize, LexError>"
    paths(target, "lexer/string", "scan_triple", signature, "TripleQuote", "Triple", "end_triple",
          ("-then-byte_at-quote", "-in_err-pos"), ("source.now", "quote_at", "kind"), evidence=endings,
          witnesses=("element-source.value", "loop-pos.pos", "loop-pos.window", "loop-pos.invariant.0.1"))
    inputs = "known.args.source.now known.args.quote_at known.args.kind known.element-source.value"
    init = f"""begin_triple {inputs} known.pos.result
        (known.requires, known.element-source.is) known.pos.is (grind default_tactic)"""
    walk = f"{inputs} known.loop-pos.pos known.loop-pos.window"
    more = f"""more_triple {walk} {block} known.in_ok-pos.field-0 known.loop-pos.invariant.0.1 {stopped}
        ({test}, grind only (known.in_ok-pos.is, known.skip_character-pos.ensures.model))"""
    jump = f"jump_triple {walk} {block} known.loop-pos.invariant.0.1 {moved} (grind default_tactic)"
    scanner_invariants(target, "lexer-string-scan_triple", module, "triple", init, jump)
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    goal = "lexer-string-scan_triple-loop-pos-preserved-2"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use jump_triple\n"
                             f"from Rattle.seedbed_python.specs.TripleBlock use settled\n{needs}")
    lib.write_text(extend_string_proof(text, goal, more))


def scan_quoted(target, name, width, step, endings):
    kind = name.title()
    module = f"Rattle.seedbed_python.specs.{kind}Quote"
    invariant = target / "proofs/Invariants.antt"
    old = f"now.args.quote_at + {width} ≤ now.pos"
    new = f"({old} ×\n      Walk{kind} now.source.now now.quote_at now.kind now.quote now.pos)"
    invariant.write_text(f"from {module} use Walk as Walk{kind}\n" + link.replace_once(invariant.read_text(), old, new))
    args = ("source.now", "quote_at", "kind")
    inputs = "known.args.source.now known.args.quote_at known.args.kind known.element-source.value"
    signature = f"fn scan_{name}(source: &[u8], quote_at: usize, kind: Literal) -> Result<usize, LexError>"
    paths(target, "lexer/string", f"scan_{name}", signature, f"{kind}Quote", kind, f"end_{name}", tuple(endings), args,
          witnesses=("element-source.value", "loop-pos.pos", "loop-pos.invariant.0.1"),
          evidence={**endings, "": "(inl (grind default_tactic, grind default_tactic))"})
    init = f"""begin_{name} {inputs} known.pos.result
        (known.requires, known.element-source.is) known.pos.is (grind default_tactic)"""
    more = f"""more_{name} {inputs} known.loop-pos.pos known.in_ok-pos.field-0
        known.loop-pos.invariant.0.1 ({step}, grind only (known.in_ok-pos.is, known.skip_character-pos.ensures.model))"""
    scanner_invariants(target, f"lexer-string-scan_{name}", module, name, init, more)


def extend_string_proof(text, goal, proof):
    start = f"{goal} known =\n    ("
    return link.replace_once(text, start + "grind default_tactic,", start + f"(grind default_tactic, {proof}),")


def scanner_invariants(target, function, module, name, init, more, loop="loop-pos"):
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_{name}, more_{name}\n{needs}")
    for ending, proof in (("init", init), ("preserved", more)):
        text = extend_string_proof(text, f"{function}-{loop}-{ending}", proof)
    lib.write_text(text)


def string_characters(target):
    file = "lexer/string"
    signature = "pub(crate) fn character_end(source: &[u8], pos: usize, kind: Literal) -> Result<usize, LexError>"
    paths(target, file, "character_end", signature, "StringCharacter", "End", "character_model",
          ("-then-byte_at-eq10", "-then-byte-lt128"), ("source.now", "pos", "kind"), recursive=True)
    skip = """fn skip_character(
    source: &[u8],
    pos: usize,
    quote_at: usize,
    kind: Literal,
) -> Result<usize, LexError>"""
    paths(target, file, "skip_character", skip, "StringCharacter", "Skip", "skip_character_model",
          ("-then-source-ne92", "-then-next-len"), ("source.now", "pos", "quote_at", "kind"), witnesses=("requires",),
          evidence={
              "-then-source-ne92": "(inl (grind default_tactic, known.character_end.ensures.model.0))",
              "-then-next-len": "(inr (grind default_tactic, inl (grind default_tactic, grind default_tactic)))",
              "": """(inr (grind default_tactic, inr (grind default_tactic,
        grind only (known.next.is, known.character_end-2.ensures.model.0))))""",
          })


def closing(target):
    file = "lexer/interpolated_string"
    ordinary = """| inr plain ↦ (None, plain.in-None.is, grind only (plain.value-is, plain.close.ensures.model))"""
    witnesses = ("field_context.result", "field_context.ensures.model")
    signature = """pub(crate) fn lex_closing_bracket(
    state: &mut Lexer,
    kind: TokenKind,
    closing: u8,
) -> Result<(), LexError>"""
    paths(target, file, "lex_closing_bracket", signature, "FieldClose", "Bracket", "bracket_model", (),
          ("state.old", "state.new", "kind", "closing"), recursive=True, witnesses=witnesses,
          evidence=f"""(elim known.match-field_context.branch [
      | inl active ↦ (Some active.in-Some.field-0, active.in-Some.is, (active.end-state, active.value-is))
      {ordinary}
    ])""")
    paths(target, file, "lex_closing_brace", "pub(crate) fn lex_closing_brace(state: &mut Lexer) -> Result<(), LexError>",
          "FieldClose", "Brace", "brace_model", (), ("state.old", "state.new"), recursive=True, witnesses=witnesses,
          evidence=f"""(elim known.match-field_context.branch [
      | inl active ↦ (Some active.in-Some.field-0, active.in-Some.is,
          grind only (active.value-is, active.close_field.ensures.model))
      {ordinary}
    ])""")


def field_changes(target):
    file = "lexer/interpolated_string"
    args = ("state.old", "state.new", "context")
    signature = "(state: &mut Lexer, context: Context) -> Result<(), LexError>"
    enter = """(inr (grind only known.if-fields-ge3.is, known.borrow-open.new,
        known.open.result, known.open.ensures.model,"""
    paths(target, file, "open_field", "fn open_field" + signature, "FieldChange", "Enter", "enter_model",
          ("-then-fields-ge3", "-in_err-open"), args, recursive=True,
          evidence={
              "-then-fields-ge3": "(inl (grind only known.if-fields-ge3.is, known.end-state, refl))",
              "-in_err-open": enter + """
        inl (known.in_err-open.field-0, known.in_err-open.is, known.end-state, refl)))""",
              "": enter + """
        inr (grind only known.in_ok-open.is, refl, (known.with_part.result,
            grind only (known.fields.is, known.with_part.ensures.model), known.replace_top.ensures.model))))""",
          })
    paths(target, file, "close_field", "fn close_field" + signature, "FieldChange", "Leave", "leave_model",
          ("-in_err-close", "-then-fields-le1"), args, recursive=True,
          witnesses=("borrow-close.new", "close.result", "close.ensures.model"),
          evidence={
              "-in_err-close": "(inl (known.in_err-close.field-0, known.in_err-close.is, known.end-state, refl))",
              "-then-fields-le1": """(inr (grind only known.in_ok-close.is, refl,
        inl (grind only known.if-fields-le1.is,
            (known.with_part.result, known.with_part.ensures.model, known.replace_top.ensures.model))))""",
              "": """(inr (grind only known.in_ok-close.is, refl,
        inr (grind only known.if-fields-le1.is, (known.with_part-2.result,
            grind only (known.fields.is, known.with_part-2.ensures.model), known.replace_top-2.ensures.model))))""",
          })


def brackets(target):
    paths(target, "lexer", "closes_last_open", "fn closes_last_open(state: &Lexer, closing: u8) -> bool",
          "BracketMatch", "Match", "bracket_match", ("-then-depth-len",), ("state.now", "closing"))
    args = ("state.old", "state.new", "kind", "closing")
    signature = "(state: &mut Lexer, kind: TokenKind, closing: u8) -> Result<(), LexError>"
    failed = "(grind only known.end-state, inl (grind default_tactic, known.end-state, refl))"
    paths(target, "lexer", "open", "fn open" + signature, "Brackets", "Open", "open_model",
          ("-then-depth-ge200",), args, recursive=True,
          evidence={"-then-depth-ge200": failed,
                    "": """(grind only known.emit.ensures.value,
        inr (grind only known.if-depth-ge200.is, refl, grind default_tactic))"""})
    paths(target, "lexer", "close", "fn close" + signature, "Brackets", "Close", "close_model",
          ("-then-not-closes_last_open",), args, recursive=True,
          witnesses=("closes_last_open.result", "closes_last_open.ensures.model"),
          evidence={"-then-not-closes_last_open": failed,
                    "": """(grind only known.emit.ensures.value,
        inr (grind only known.if-not-closes_last_open.is, grind default_tactic, refl, grind default_tactic))"""})


def lex_colon(target):
    paths(target, "lexer/interpolated_string", "lex_colon",
          "pub(crate) fn lex_colon(source: &[u8], state: &mut Lexer)",
          "Colon", "Checked", "colon_model", ("-else-field_context",),
          ("source.now", "state.old", "state.new"), recursive=True, unit=True,
          witnesses=("field_context-context.result", "field_context-context.ensures.model"),
          evidence={
              "-else-field_context": """(None, known.in-None.is, (
        grind only known.emit.ensures.value, known.byte_at.result, known.byte_at.ensures.model,
        known.with_equal-kind.result.0, known.with_equal-kind.result.1,
        grind only known.with_equal-kind.ensures.value, grind only known.with_equal-kind.ensures.value,
        grind default_tactic, known.emit.ensures.model))""",
              "": """(Some known.in-Some.field-0, known.in-Some.is, (
        known.borrow-emit-2.new, known.emit-2.ensures.model, known.with_part.result,
        known.with_part.ensures.model, known.replace_top.ensures.model))""",
          })


def lex_exclamation(target):
    paths(target, "lexer/interpolated_string", "lex_exclamation",
          "pub(crate) fn lex_exclamation(source: &[u8], state: &mut Lexer) -> Result<(), LexError>",
          "Exclamation", "Checked", "exclamation_model", ("-then-byte_at-eq61", "-then-context_levels-gt0"),
          ("source.now", "state.old", "state.new"), recursive=True, witnesses=("byte_at.result", "byte_at.ensures.model"),
          evidence={
              "-then-byte_at-eq61": """(grind only known.emit.ensures.value,
        inl (grind only known.if-byte_at-eq61.is, grind default_tactic, known.emit.ensures.model, refl))""",
              "-then-context_levels-gt0": """(grind only known.emit-then-context_levels-gt0.ensures.value,
        inr (grind only known.if-byte_at-eq61.is, inl (grind only known.if-context_levels-gt0.is,
            known.emit-then-context_levels-gt0.ensures.model, refl)))""",
              "": """(grind only known.end-state, inr (grind only known.if-byte_at-eq61.is,
        inr (grind only known.if-context_levels-gt0.is, known.end-state, refl)))""",
          })


def lex_operator(target):
    lib = target / "proofs/Lib.antt"
    lib.write_text("from Rattle.seedbed_python.specs.DispatchTable use operator_dispatch\n" + lib.read_text())
    def delimiter(n, call):
        return f"(grind only way.in_{n}.is, grind only (way.value-is, way.{call}.ensures.model))"

    cases = []
    for arm, group in (("inl", ((40, "open"), (91, "open-in_91"), (123, "open-in_123"))),
                       ("inr", ((41, "lex_closing_bracket"), (93, "lex_closing_bracket-in_93"), (125, "lex_closing_brace")))):
        first, second, third = (delimiter(*entry) for entry in group)
        cases.extend((f"inl ({arm} (inl {first}))", f"inl ({arm} (inr (inl {second})))",
                      f"inl ({arm} (inr (inr {third})))"))
    cases.append("inr (inl (grind only way.in_58.is, way.lex_colon.ensures.model, grind only way.value-is))")
    cases.append("inr (inr (inl (grind only way.in_33.is, grind only (way.value-is, way.lex_exclamation.ensures.model))))")
    cases.append("""inr (inr (inr (grind only way.in_default.is,
          (way.byte_at-second.result, way.byte_at-third.result,
          way.byte_at-second.ensures.model, way.byte_at-third.ensures.model,
          way.operator.result, way.operator.ensures.model,
          elim way.match-operator.branch [
            | inl yes_hit ↦ (Some yes_hit.in-Some.field-0, yes_hit.in-Some.is,
                (grind only (way.operator.ensures.size _ yes_hit.in-Some.is), yes_hit.emit.ensures.model,
                 grind only (way.value-is, yes_hit.value-is)), grind only yes_hit.emit.ensures.value)
            | inr absent ↦ (None, grind default_tactic, grind default_tactic, grind default_tactic)
          ]))))""")
    signature = "fn lex_operator(source: &[u8], state: &mut Lexer) -> Result<(), LexError>"
    paths(target, "lexer", "lex_operator", signature, "OperatorScan", "Checked", "operator_scan", (),
          ("source.now", "state.old", "state.new"), witnesses=("element-source.value", "requires", "element-source.is"),
          evidence=f"""(grind only (known.requires, known.ranges.source-length, known.wide_words.address_space))
    (operator_dispatch, {native_rules.branches(cases, "source")})""")


def lex_token(target):
    evidence = dict.fromkeys(("-then-not-starts_number", "-in_err-end", "-in_34", "-then-is_quote",
                              "-in_err-end-2", "-else-starts_name"), "(inr (inr (grind default_tactic)))")
    branches = tuple(evidence)
    evidence["-then-is_quote"] = """(inr (inr (grind only known.in_default.is,
        grind only known.after-if-byte-ge97.branch,
        λ _. inr ((λ plain. plain known.scan_prefix-quote_at.result known.scan_prefix-quote_at.ensures.value
            (grind only (known.byte_at.ensures.value, known.is_quote.ensures.value, known.if-is_quote.is))),
            known.prefix_letter.result, known.prefix_letter.ensures.model,
            (known.if-prefix_letter-ne0.is, known.scan_prefix-quote_at.result, known.scan_prefix-quote_at.ensures.model,
             known.byte_at.result, known.byte_at.ensures.model, grind only (known.is_quote.ensures.model, known.if-is_quote.is)),
            known.lex_quoted-then-is_quote.ensures.model))))"""
    evidence["-in_err-end-2"] = """(inr (inr (grind only known.in_default.is, λ _.
        (grind only (known.starts_name.ensures.model, known.if-starts_name.is),
         known.lex_name-end.result, known.lex_name-end.ensures.model,
         Err known.in_err-end-2.field-0, known.in_err-end-2.is, (known.end-state, refl)),
         grind only (known.not-then-byte-ge97.branch, known.not-then-byte-ge65.branch, known.if-byte-eq95.is))))"""
    evidence[""] = """(elim known.after-if-byte-ge48.branch [
        | inl numeric ↦ inr (inr (grind only numeric.after-if-byte-ge48-2.branch))
        | inr rest ↦ elim rest [
            | inl hash ↦ inl (grind only hash.in_35.is, refl, hash.lex_comment.ensures.model)
            | inr other ↦ elim other [
                | inl line ↦ inr (inl (grind only line.in_10.is, refl, line.lex_newline.ensures.model))
                | inr names ↦ inr (inr (elim names [
                    | inl word ↦ (grind only word.in_default.is, grind only word.after-if-byte-ge97.branch, λ _. inl
                        (word.prefix_letter.result, word.prefix_letter.ensures.model,
                         elim word.if-prefix_letter-ne0.branch [
                           | inl scan ↦ inr (scan.if-prefix_letter-ne0.is, scan.scan_prefix-quote_at.result,
                               scan.scan_prefix-quote_at.ensures.model, scan.byte_at.result, scan.byte_at.ensures.model,
                               grind only (scan.is_quote.ensures.model, scan.if-is_quote.is))
                           | inr skip ↦ inl skip.if-prefix_letter-ne0.is
                         ], word.scan_name-end.result, word.scan_name-end.ensures.model,
                         (word.keyword.result, grind default_tactic, word.keyword.ensures.model,
                          word.emit-then-byte-eq95.ensures.model, refl,
                          grind only word.emit-then-byte-eq95.ensures.value)))
                    | inr name ↦ (grind only name.in_default.is, λ _.
                        (grind only (name.starts_name.ensures.model, name.if-starts_name.is),
                         name.lex_name-end.result, name.lex_name-end.ensures.model,
                         Ok name.in_ok-end-2.field-0, name.in_ok-end-2.is,
                         (name.keyword-then-starts_name.result,
                          name.lex_name-end.ensures.progress _ name.in_ok-end-2.is,
                          name.keyword-then-starts_name.ensures.model, name.emit-then-starts_name.ensures.model, refl,
                          grind only name.emit-then-starts_name.ensures.value)),
                         grind only (name.not-then-byte-ge97.branch, name.not-then-byte-ge65.branch, name.if-byte-eq95.is))
                  ]))
              ]
          ]
    ])"""
    operators = {
        "-then-not-starts_number": "λ _. known.lex_operator.ensures.model",
        "-else-starts_name": "λ _. known.lex_operator-else-starts_name.ensures.model",
        "-in_err-end": """grind only (known.after-if-byte-ge48-2.branch,
        known.not-then-byte-eq46-then-byte-eq46.branch)""",
        "": "grind only known.after-if-byte-ge48.branch",
    }
    numbers = {
        "-in_err-end": """λ _. (known.lex_number-end.result, known.lex_number-end.ensures.model,
            Err known.in_err-end.field-0, known.in_err-end.is, (grind default_tactic, refl))""",
        "": """λ first. elim known.after-if-byte-ge48.branch [
          | inl num ↦ (num.lex_number-end.result, num.lex_number-end.ensures.model,
              Ok num.in_ok-end.field-0, num.in_ok-end.is,
              (num.emit.ensures.model, refl, grind only num.emit.ensures.value))
          | inr rest ↦ absurd (grind only (first, rest))
        ]""",
    }
    quotes = {
        "-in_34": "λ _. known.lex_quoted.ensures.model",
        "": """λ mark. elim known.after-if-byte-ge48.branch [
          | inl num ↦ absurd (grind only (mark, num.after-if-byte-ge48-2.branch))
          | inr rest ↦ elim rest [
              | inl hash ↦ absurd (grind only (mark, hash.in_35.is))
              | inr other ↦ elim other [
                  | inl line ↦ absurd (grind only (mark, line.in_10.is))
                  | inr names ↦ elim names [
                      | inl word ↦ absurd (grind only (mark, word.in_default.is))
                      | inr name ↦ absurd (grind only (mark, name.in_default.is))
                    ]
                ]
            ]
        ]""",
    }
    evidence = {k: f"({operators.get(k, 'grind default_tactic')}) ({numbers.get(k, 'grind default_tactic')}) "
                   f"({quotes.get(k, 'grind default_tactic')}) {v}"
                for k, v in evidence.items()}
    paths(target, "lexer", "lex_token", "fn lex_token(source: &[u8], state: &mut Lexer) -> Result<(), LexError>",
          "Trivia", "Checked", "token_model", branches, ("source.now", "state.old", "state.new"),
          witnesses=("element-source.value", "requires", "element-source.is"), evidence=evidence)


def lex_code(target):
    head = """(inr (known.after-if-at_line_start.state,
        elim known.after-if-at_line_start.branch [
          | inl line ↦ inl (grind only (line.if-at_line_start.is, line.if-depth-eq0.is),
              grind only (line.state-is, line.in_ok-lex_line_start.is, line.lex_line_start.ensures.model),
              grind only (line.state-is, line.lex_line_start.ensures.context))
          | inr skip ↦ inr (grind only skip.not-then-at_line_start.branch, grind only skip.state-is)
        ], """
    evidence = {
        "-in_err-lex_line_start": """(inl (known.in_err-lex_line_start.field-0,
        grind default_tactic, grind default_tactic, refl))""",
        "-in_err-pos": head + "(Err known.in_err-pos.field-0, grind default_tactic, grind default_tactic)))",
        "": head + """(Ok known.in_ok-pos.field-0, grind default_tactic,
            (grind default_tactic, elim known.if-pos-len.branch [
              | inl more ↦ inl (grind default_tactic, grind only (more.lex_token.ensures.model, more.value-is))
              | inr stop ↦ inr (grind default_tactic)
            ]))))""",
    }
    paths(target, "lexer", "lex_code", "fn lex_code(source: &[u8], state: &mut Lexer) -> Result<(), LexError>",
          "Code", "Checked", "code_model", ("-in_err-lex_line_start", "-in_err-pos"),
          ("source.now", "state.old", "state.new"), evidence=evidence)


def lex_step(target):
    evidence = """(grind only (known.requires.0, known.ranges.source-length, known.wide_words.address_space))
    (elim known.match-text_context.branch [
        | inl text ↦ inl (text.in-Some.field-0, text.in-Some.is, grind only (text.value-is, text.lex_text.ensures.model))
        | inr run ↦ inr (grind only run.in-None.is, grind only (run.value-is, run.lex_code.ensures.model))
    ])"""
    paths(target, "lexer", "lex_step", "fn lex_step(source: &[u8], state: &mut Lexer) -> Result<(), LexError>",
          "LexStep", "Step", "lex_step_model", (), ("source.now", "state.old", "state.new"),
          witnesses=("text_context.result", "text_context.ensures.model"), evidence=evidence)


def prepare(folder, result, target, *, keyword_table=False, select_sign=False):
    assemble(folder, result, target, keyword_table=keyword_table, select_sign=select_sign)
    check_public_contracts(target)


def model_modules(specs, *, select_sign):
    modules = ("Computation", "Results", "Inputs", "Storage", "Setup", "Early", "Depth", "Lookahead",
               "Conditions", "Spans", "Arena", "Actions", "Stopped", "Items", "Copies", "Lists", "Steps", "FileTail",
               "ActionPlan", "CompoundActions", "SpanActions", "ArgumentValues", "Collect", "Extend", "SlashArguments",
               "BuildArguments", "ListItems",
               "ByteTests", "ByteCases", "Emission",
               "Comments", "Newlines", "Utf8Bytes", "Spelling", "Widths", "Decode", "TextStatus", "TextCheck",
               "TokenErrors", "Runs", "Marker", "First", "Second", "EncodingNames", "LexerStart", "TokenStartup",
               "Implicit", "Contexts", "Restore", "DedentLoop", "Dedents", "EndMarker", "Finish", "Lexical", "Agreement", "Whole",
               "Trace", "TextContext", "FieldContext", "ReplaceContext", "Blanks", "Stack", "Saves", "Capacity", "Indent",
               "Columns", "LeadStep", "Leading",
               "LexerTry", "LineStart", "Dispatch", "Punctuation", "NumberToken", "Trivia", "Code", "LexStep", "TokenLoop",
               "BatchPrefix", "BatchTokens", "BatchLex",
               "CommentLines", "NameSource",
               "TokenChoice", "KeywordRules", "KeywordStatement", "KeywordCases", "DeleteStmt", "ExpressionStart", "CachedArgument",
               "LookaheadRules", "OptionalMatch", "SliceInput", "DisplayInput", "PairRun", "DictPair", "DictGather", "DictDisplay", "SliceBounds", "SliceChoice", "Tuples", "StarList", "OptionalNode", "YieldExpr", "StatementSuffix", "ExpressionList", "BinaryOperator", "BinaryStep", "BinaryStart",
               "Comparison", "ComparisonLoop", "ComparisonTail", "ComparisonEntry", "Boolean",
               "FreshMemo", "Disjunction", "Conditional", "LambdaExpr", "LambdaReady", "ExpressionReady", "WholeCalls", "ExpressionEntry", "AtomGate", "Atom", "PrimaryEntry", "PrimaryTail", "GeneratorCall", "CallRest", "Invoke", "PrimaryRaw", "Subscript", "IndexGrowth",
               "Guarded", "Edges", "Opening", "NamedExpr", "ArgumentInput", "ArgumentItem", "BuildNode", "UnaryPlans", "Unary", "Power", "Augassign",
               "Bypass", "Skip", "BareName", "KeywordGate", "PatternMark", "ListEqual", "StatementEntry", "StatementItems", "OneBatch",
               "StatementList", "SimpleReady", "ParameterReady", "PatternReady", "CompoundReady", "WholeStatements", "BatchEntry", "BatchStream", "StreamFile", "WholeFile", "PrefixFlags", "MixedStep", "CheckTests", "ConversionName", "ConversionStep", "CheckLoop", "MixedLoop", "ConversionLoop", "DigitScan", "DigitStep", "DigitLoop", "RangeTest", "HexLoop", "CloseLoop", "EscapeStep", "NoEscape", "EscapeScan", "StringEscapes", "NestSteps", "EscapeLoop", "AsciiSource", "AliasSpan", "NoAlias", "StreamNeeds", "ConstantWord", "ConstantName", "FieldStep", "FieldVisit", "FieldLoop", "StreamLoop", "CheckChain", "FutureLetters", "FutureName", "FutureWords", "TreeViews",
        "TreeReads", "IdLoop", "AliasLoop", "FutureScan", "ComplexValue", "MarkOps", "MarkCount",
    "VisitOps", "MarkScan", "ComplexParts", "WholeCheck", "WholeCorrect", "Blocks", "Series", "Branch",
               "ElseBlock", "TryTail", "HandlerBody", "HandlerStart", "HandlerTypes", "HandlerName",
               "HandlerChoice", "GatherLoop", "TryStatement", "Decorators",
               "KeywordArgument", "KeywordLoop", "KeywordGather", "KeywordTail", "KeywordChoice",
               "PositionalArguments", "CallInput", "CallArguments", "OptionalChild", "ClassArguments",
               "DefinitionName", "ClassHeader", "Definitions", "FunctionFinish", "FunctionTail",
               "ParameterName", "ParameterFollow", "ParameterDefault", "LambdaDefault", "NodeRun", "ParameterRun", "ForClauses", "ClauseRun", "Comprehension", "DefaultRun", "ParameterSlash", "LambdaGroups",
               "ParameterStar", "LambdaStar", "ParameterTail", "ParameterParts", "ParameterEntry", "FunctionParameters", "FunctionHeader",
               "WhileLoop", "IfChain",
               "ForHeader", "FlavorProbe", "ForLoop", "WithItem",
               "WithItems", "WithParen", "WithRetry", "WithChoice", "WithStatement", "CompoundEntry", "Nesting",
               "SingleNode", "Constants", "SoftWords",
               "Wildcard", "MatchStart", "CompoundGuard", "CompoundOrder", "NameActions", "Capture", "ChildNode",
               "PatternNodes", "Choices", "BatchStep", "BatchLoop",
               "PassStatements", "BatchFile", "Display", "DisplayChoice", "BatchParse",
               "FloatMark", "OperatorTail", "BracketMatch", "Brackets", "FieldChange", "FieldClose", "Colon", "Exclamation", "OperatorScan",
               "StringCharacter", "StringLoop", "SingleQuote", "PlainBlock", "TripleBlock", "TripleQuote", "StringRead", "QuoteStart", "Quoted",
               "TextStops", "QuoteEnd", "ScanTry", "TextCursor", "TextEscape", "TextCharacter", "TextScan",
               "LexText",
               "PrefixEnd", "PrefixHas", "UnicodeMarker", "StringNode", "FirstConstant", "JoinConstants",
               "JoinedParts", "StringStart", "StringRuns", "StringFallback", "StringEntry", "StringPieces", "PieceRuns", "StringItems",
               "LiteralRun", "EmptyItems", "FoldRun", "FoldItems", "FillLists", "RoomFor",
               "TemplatePart", "CollectParts", "ItemJoin", "ContinuationWidth", "EmptyText", "ContentRange",
               "PartItems", "StringEdges", "Openers", "EnclosingRaw", "FormatRaw", "EscapeEnd", "PairScan", "StringTrim",
               "PieceCount", "TextPieces", "NodeValues", "StringDisplay", "FullFormat", "FieldInfo", "DebugPair",
               "BuildField", "Replacement", "StringChoice", "StringDepth",
               "NumericKind", "NumberNodes", "SignedNumbers", "ComplexNumbers", "LiteralChoice",
               "PatternOr", "PatternAs", "PatternSequence", "PatternPair", "PatternLoop", "PatternGather",
               "PatternMapping", "PatternEnd", "PatternRest", "MappingChoice", "KeywordRanges", "PatternClass",
               "ClassPatterns", "PatternEntry", "SoftPrefix", "CaseBlock", "MatchStatement",
               "RadixDigits", "NumberGroups", "NumberWords",
               "NumberTail", "NumberTry", "NumberFloat", "NumberBase", "NumberStart",
               "KeywordLookup", "KeywordSlots", "RuleValues", "RuleReady", "PublicRule", "ImportAlias", "Singletons", "Separated", "StarEntry", "IndexedItems",
               "OperandCursor", "RepeatStep", "Repeat", "RepeatName", "GatherNames", "Declarations", "ImportNames",
               "LambdaParam", "LambdaFollow", "PlainParams", "CommaLoop", "CommaLists", "ForClause", "TargetList", "TargetSequence", "TargetAtom", "TargetLookahead", "TargetAttribute",
               "TargetSubscript", "TargetInput", "TargetStart", "TargetCalls", "TargetGrowth", "TargetFinal", "StarredTarget", "TargetMemo", "TargetLoop", "SingleTarget",
               "Annotation", "AnnotatedName", "AnnotatedTarget", "Augmented", "AssignmentScan",
               "AssignedTargets", "ChainedAssignment", "Assignment", "StarredParameter", "TypeVariable", "TypeParameters", "TypeAlias",
               "SequenceFront", "MatchSubject", "LambdaSlash", "MemoSlots", "MemoRead",
               "MemoEncode", "MemoExtra", "MemoWrite", "Remember", "Cached", "StopGrowth", "GrowthStep", "Growth", "GuardedGrowth",
               "Dotted", "ColdMemo", "OperandMemo", "NodeText", "NodeShape", "DottedAlias", "ImportStatement", "ListToken",
               "ImportStar", "ImportTargets",
               "ImportLevel", "SkipDots", "FromImport", "Ordered", "Attribute", "RangeSearch", "XidSelection",
               "ConversionScalar", "ConversionLetter", "NameWidth", "ScanName", "LexName", "TokenWrite", "PrefixScan", "AsciiName")
    modules += ("UnicodeTable", "UnicodeMove", "UnicodeName")
    if select_sign:
        modules += ("SignChoice",)
    exports = ("Projection", "Kinds", "KeywordTable", "ConversionKeys", *modules, "LambdaRun", "LambdaTail",
               "LambdaParts", "Guards", "ExpressionTable", "Cases", native_lists.MODULE,
               "ByteResults", "DispatchTable", "SymbolTable", "OrderedCalls", "WrapperCalls", "MemoCalls",
               "ComparisonCalls", "NodeCalls", "EdgeRules", "OpenRules", "DisplayRules", "TargetDisplay",
               "BinaryLevels", "RuleCalls")
    for module in exports:
        if (specs / f"{module}.antt").exists():
            raise SystemExit(f"model would overwrite native specification {module}.antt")
    return modules, exports


def assemble(folder, result, target, *, keyword_table, select_sign):
    keyword_table = keyword_table or select_sign
    modules, exports = model_modules(link.RATTLE / "specs", select_sign=select_sign)
    validate(folder, result)
    for name in ("src", "tests", "examples", "specs", "proofs"):
        shutil.copytree(link.RATTLE / name, target / name)
    parts = library(result, target)
    link.build_file(target, large=True)
    types = (folder / "implementation/SeedbedPython/Types.lean").read_text()
    draft = result / "out/draft"
    rows = list(port_chunks.rows(draft / "SeedbedPython.Types.jsonl"))
    specs = target / "specs"
    (specs / "Projection.antt").write_text(native_types.projections(types, rows))
    (specs / "Kinds.antt").write_text(native_cases.token_kinds(types, rows))
    (_, _, labels), = native_cases.enums(types, rows)["TokenKind"]
    (specs / "KeywordTable.antt").write_text(native_keywords.certificate((specs / "Keywords.antt").read_text()))
    for module in modules:
        file = f"{module}.antt"
        shutil.copyfile(link.RATTLE / "linked" / file, specs / file)
    table = specs / "UnicodeTable.antt"
    table.write_text(native_unicode.certificate(table.read_text(), (target / "src/check/unicode.rt").read_text(),
                                                native_unicode.arrays(draft, parts)))
    root = specs / "Lib.antt"
    imports = "".join(f"pub mod {module}\n" for module in exports)
    root.write_text(imports + root.read_text())
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, "from Rattle.seedbed_python.specs.ListEqual use"
                                     " change_list\n" + needs))
    contract(target, "parser/action", "widen", "value", "result ≡ value", "Widen", "widen")
    contract(target, "parser", "memo_found", "entry", "result ≡ Ok (memo.found entry)", "MemoFound", "memo_found")
    memo_slots(target)
    memo_access(target)
    cached_calls(target)
    cached_argument(target)
    dotted_names(target)
    operand_memo(target)
    attributes(target)
    contract(target, "parser", "is_layout", "kind", "result ≡ input.layout kind", "Layout", "layout_model")
    contract(target, "parser", "is_significant", "kind", "result ≡ input.significant kind",
             "Significant", "significant_model")
    contract(target, "parser", "significant_tokens", "tokens.now", "result ≡ input.filtered tokens.now",
             "Filtered", "filtered_model", specs="Inputs", reuse=True)
    contract(target, "parser", "ends_with_end_of_file", "tokens.now", "(result ≡ true) ↔ input.Ends tokens.now",
             "EndsModel", "ends_model", specs="Inputs")
    contract(target, "parser", "empty_row", "", "result ≡ memo.empty_row", "Row", "row_model", specs="Storage")
    contract(target, "parser", "empty_memo", "count", "memo.Initial count result",
             "Table", "table_model", specs="Storage", reuse=True)
    start_parser(target)
    depth(target)
    lookahead(target)
    soft_words(target)
    spans(target)
    arena(target)
    actions(target)
    initial = list(port_chunks.rows(draft / "SeedbedPython.FunsPart001.jsonl"))
    later = port_chunks.rows(draft / "SeedbedPython.FunsPart021.jsonl")
    native_guards.attach(target, types, rows, {"impl": initial, "later": later}, paths)
    repeat_line(target)
    native_lists.attach(target, paths)
    native_actions.attach(target, paths)
    native_actions.spans(target, paths)
    native_actions.arguments(target, paths)
    native_collect.attach(target, paths)
    native_collect.extend(target, paths)
    native_collect.split_slash(target, paths)
    native_collect.list_items(target, paths)
    native_actions.make_arguments(target, paths)
    native_actions.finish_parameters(target, paths)
    native_file.parse_file(target, paths, pattern_signature("parse_file"), MEMO_ARGS[:-1])
    if not keyword_table:
        keyword_lookup(target)
    keyword_rules(target)
    delete_stmt(target)
    keyword_statement(target)
    statement_entry(target)
    whole_statements(target)
    simple_gathered(target)
    simple_batch(target)
    statement_batch(target)
    statement_lists(target)
    lookahead_rules(target)
    binary_operator(target)
    native_binary.attach(target, paths, ensure_model, pattern_signature)
    unary(target, select_sign=select_sign)
    power(target)
    comparisons(target)
    (_, _, tags), = native_cases.enums(types, rows)["Compare"]
    native_comparisons.attach(target, draft, tags, paths, pattern_signature, choice_evidence)
    native_comparisons.repeat_pairs(target, paths)
    native_comparisons.compare_tail(target, paths)
    comparison_entry(target)
    boolean(target)
    disjunction(target)
    conditional(target)
    lambda_expression(target)
    expression_entry(target)
    star_entry(target)
    native_atoms.atom_strings(target, paths, MEMO_ARGS[:-1])
    native_atoms.literal_strings(target, paths, MEMO_ARGS[:-1])
    primary_entry(target)
    primary_tails(target)
    primary_raw(target)
    named_expressions(target)
    argument_items(target)
    keyword_arguments(target)
    keyword_loop(target)
    keyword_gather(target)
    keyword_tail(target)
    keyword_choice(target)
    positional_arguments(target)
    call_arguments(target)
    class_arguments(target)
    class_header(target)
    definitions(target)
    function_finish(target)
    function_tail(target)
    function_parameters(target)
    function_header(target)
    parameter_names(target)
    parameter_follow(target)
    parameter_defaults(target)
    parameter_defaults(target, is_lambda=True)
    parameter_run(target)
    default_runs(target)
    lambda_runs(target)
    parameter_slash(target)
    parameter_slash(target, is_lambda=True)
    parameter_star(target)
    parameter_star(target, is_lambda=True)
    parameter_tail(target, is_lambda=True)
    parameter_parts(target, is_lambda=True)
    parameter_tail(target)
    parameter_parts(target)
    parameter_entry(target)
    augassign(target)
    single_node(target)
    constants(target)
    wildcard(target)
    match_start(target)
    compound_guards(target)
    compound_order(target)
    blocks(target)
    branch_header(target)
    clause_blocks(target)
    try_tail(target)
    handler_body(target)
    handler_starts(target)
    handler_types(target)
    handler_name(target)
    handler_choice(target)
    gather_loops(target)
    decorators(target)
    try_statement(target)
    while_loop(target)
    conditional_statements(target)
    for_header(target)
    compound_flavor(target)
    for_loop(target)
    with_item(target)
    with_items(target)
    with_parentheses(target)
    with_retry(target)
    with_clauses(target)
    with_statement(target)
    compound_entry(target)
    name_actions(target)
    captures(target)
    pattern_nodes(target)
    star_pattern(target)
    float_mark(target)
    prefix_end(target)
    prefix_has(target)
    unicode_marker(target)
    string_node(target)
    first_constant(target)
    concatenate_constants(target)
    joined_parts(target)
    string_pieces(target)
    piece_runs(target)
    string_items(target)
    literal_run(target)
    empty_items(target)
    fold_run(target)
    fold_items(target)
    fill_lists(target)
    room_for(target)
    template_part(target)
    collect_parts(target)
    template_join(target)
    continuation_width(target)
    text_is_empty(target)
    content_range(target)
    part_items(target)
    string_edges(target)
    openers(target)
    enclosing_raw(target)
    format_raw(target)
    escape_end(target)
    pair_step(target)
    string_trim(target)
    piece_count(target)
    text_pieces(target)
    node_values(target)
    string_display(target)
    full_format(target)
    field_info(target)
    debug_pair(target)
    build_fields(target)
    replacement_fields(target)
    string_start(target)
    string_choice(target)
    string_runs(target)
    string_fallback(target)
    string_entry(target)
    numeric_kind(target)
    numbers(target)
    signed_numbers(target)
    complex_numbers(target)
    literal_choices(target)
    pattern_or(target)
    pattern_as(target)
    pattern_sequence(target)
    case_block(target)
    comprehension_clause(target)
    comprehension_clauses(target)
    comprehension_displays(target)
    match_statement(target)
    pattern_pairs(target)
    pattern_loop(target)
    pattern_gather(target)
    pattern_mapping(target)
    pattern_end(target)
    pattern_rest(target)
    mapping_choice(target)
    keyword_ranges(target)
    pattern_class(target)
    class_patterns(target)
    pattern_entry(target)
    import_alias(target)
    dotted_alias(target)
    indexed_positions(target)
    node_shapes(target)
    singletons(target)
    separated_item(target)
    repeat_separated(target)
    repeat_lambda_params(target)
    comma_loops(target)
    comma_lists(target)
    target_lists(target)
    target_sequences(target)
    target_atoms(target)
    target_lookahead(target)
    target_attributes(target)
    target_subscripts(target)
    target_calls(target)
    target_entry(target)
    whole_calls(target)
    target_final(target)
    starred_targets(target)
    target_memo(target)
    single_targets(target)
    annotation_parts(target)
    starred_parameters(target)
    type_parameter(target)
    type_parameters(target)
    type_alias(target)
    annotated_name(target)
    annotated_target(target)
    augmented_assignment(target)
    assignment_scan(target, labels)
    assigned_targets(target)
    chained_assignment(target)
    assignment(target)
    sequence_front(target)
    match_subject(target)
    import_names(target)
    import_statement(target)
    import_star(target)
    import_targets(target)
    import_level(target)
    skip_dots(target)
    repeat_name(target)
    gathered_names(target)
    declarations(target)
    named_import(target)
    relative_import(target)
    native_choices.attach(target, paths, pattern_signature, choice_evidence)
    native_wrappers.attach(target, draft, paths, pattern_signature, choice_evidence)
    native_wrappers.memo_calls(target, draft, paths, pattern_signature, depth_evidence)
    native_nodes.attach(target, draft, paths, pattern_signature, child_call, choice_evidence)
    native_edges.attach(target, draft, paths, pattern_signature, child_call)
    native_opening.attach(target, paths, pattern_signature)
    native_displays.attach(target, paths, pattern_signature)
    native_displays.choices(target, paths, pattern_signature, choice_evidence)
    atoms(target)
    lambda_param(target)
    lambda_follow(target)
    optional_matches(target)
    dict_pairs(target)
    dict_gather(target)
    dict_display(target)
    slice_bounds(target)
    slice_choices(target)
    tuples(target)
    expression_lists(target)
    star_lists(target)
    optional_nodes(target)
    yield_expressions(target)
    statement_suffixes(target)
    lambda_slash(target)
    rule_values(target)
    native_rules.attach(target, paths)
    native_check.string_flags(target, paths)
    native_check.mixed_step(target, paths)
    native_check.conversion_step(target, paths)
    native_check.digit_step(target, paths)
    native_check.digit_loop(target, paths)
    native_check.token_loops(target, paths)
    native_check.escape_leaves(target, paths)
    native_unicode.unicode_move(target, paths)
    native_unicode.unicode_name(target, paths)
    native_check.escape_steps(target, paths)
    native_no_escape.attach(target, paths)
    native_check.string_scans(target, paths)
    native_check.nest_steps(target, paths)
    native_check.escape_loop(target, paths)
    native_check.stream_loop(target, paths)
    native_check.token_pass(target, paths)
    native_fields.attach(target, paths)
    native_ascii_source.attach(target, paths)
    native_no_alias.attach(target, paths)
    native_check.future_names(target, paths)
    native_check.tree_views(target, paths)
    native_check.alias_checks(target, paths)
    native_check.future_step(target, paths)
    native_check.future_scan(target, paths)
    native_check.complex_values(target, paths)
    native_check.mark_steps(target, paths)
    native_check.visit_steps(target, paths)
    native_check.mark_loops(target, paths)
    native_file.parse(target, paths)
    native_check.whole_check(target, paths)
    native_check.whole_correct(target, paths)
    byte_tests(target)
    number_groups(target)
    number_words(target)
    number_tail(target)
    number_float(target)
    number_base(target)
    number_start(target)
    native_bytes.attach(target, paths)
    native_bytes.operators(target, paths)
    utf8_bytes(target)
    xid_selection(target)
    range_search(target)
    conversion_letter(target)
    constant_letter(target)
    future_letter(target)
    native_constant.word(target, paths)
    native_constant.names(target, paths)
    name_widths(target)
    scan_name(target)
    scan_prefix(target)
    lex_name(target)
    decode_widths(target)
    source_text(target)
    token_startup(target)
    native_batch.attach(target, paths)
    declaration_runs(target)
    lexer_start(target)
    implicit_line(target)
    contexts(target)
    field_context(target)
    replace_contexts(target)
    save_stacks(target)
    columns(target)
    scan_step(target)
    leading(target)
    line_start(target)
    indent(target)
    restore_indent(target)
    dedent_loop(target)
    dedents(target)
    indentation_context(target)
    finish(target)
    emission(target)
    comments(target)
    newlines(target)
    lex_exclamation(target)
    lex_colon(target)
    brackets(target)
    field_changes(target)
    closing(target)
    string_characters(target)
    scan_single(target)
    plain_block(target)
    triple_block(target)
    scan_triple(target)
    lex_string(target)
    lex_string_start(target)
    lex_quoted(target)
    text_stops(target)
    lex_string_end(target)
    skip_escape(target)
    text_characters(target)
    scan_text(target)
    lex_text(target)
    lex_operator(target)
    lex_token(target)
    lex_code(target)
    lex_step(target)
    native_cases.attach(target, types, rows, initial)
    check_program(folder / "implementation/src", target / "src")
    if keyword_table:
        native_keywords.install(target)
        keyword_lookup(target, table=True)
    if select_sign:
        native_keywords.install_sign(target)
    native_deps.resolve_package(target, parts)


def quoted(build):
    cache = build / "bench.verdict.cache"
    files = {path.name: path.read_bytes() for path in cache.glob("Quoted*.oantt")}
    if not files.get("Quoted-seedbed_python.oantt") or not all(files.values()):
        raise ValueError(f"missing quoted MIR in {cache}")
    return files


def verify(folder, result, rattle, jobs, *, keyword_table=False, select_sign=False):
    keyword_table = keyword_table or select_sign
    with tempfile.TemporaryDirectory(prefix="model_", dir=link.RATTLE) as tmp:
        target = Path(tmp)
        prepare(folder, result, target, keyword_table=keyword_table, select_sign=select_sign)
        baseline = Path()
        if keyword_table:
            baseline = Path(target.name) / "runtime"
            native_keywords.prepare(link.RATTLE / baseline, select_sign=select_sign)
        label = f"//python/{baseline}:bench" if keyword_table else ":bench"
        subprocess.run(
            ["bazel", "build", f"--override_module=rattle={rattle}/rattle", f"--jobs={jobs}",
             label, f"//python/{target.name}:bench"],
            cwd=link.RATTLE,
            check=True,
        )
        builds = link.RATTLE.parent / "bazel-bin/python"
        peer = builds / target.name
        verdict = peer / "bench.verdict.axioms"
        if re.findall(r"^axiom (\S+),", verdict.read_text(), re.M) != link.AXIOMS:
            raise SystemExit("unexpected axioms in the implementation link")
        original = quoted(builds / baseline)
        if original != quoted(peer):
            raise SystemExit("the implementation link changed the quoted MIR")
        if not filecmp.cmp(builds / baseline / "bench", peer / "bench", shallow=False):
            raise SystemExit("the implementation link changed the benchmark")
        name = "sign-choice" if select_sign else "keyword-table" if keyword_table else "implementation"
        shutil.copyfile(verdict, result / f"{name}.verdict.axioms")
        print(f"Native implementation contracts checked with {len(original)} identical MIR files and identical O3 output")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Link native contracts to the extracted Rattle functions")
    parser.add_argument("folder", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("--rattle", type=Path, default=link.RATTLE.parents[1] / ".tools/rattle")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--keyword-table", action="store_true", help="verify the generated keyword table package")
    parser.add_argument("--select-sign", action="store_true", help="verify the keyword table and unary sign dispatch")
    args = parser.parse_args()
    verify(args.folder.resolve(), args.result.resolve(), args.rattle.resolve(), args.jobs,
           keyword_table=args.keyword_table, select_sign=args.select_sign)
