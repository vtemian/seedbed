from __future__ import annotations

OWN_HEADER = {"object_check", "field_check", "overload_check"}
WITH_SIBLINGS = {"overload_check"}


def lower(group, plan):
    ranks = dict(group.rows)
    body = []
    for arm in plan["arms"]:
        probe, slot = arm["selector"], arm["slot"]
        rank = ranks[arm["label"]]
        body.append(f"""        if let Some(span) = observe::{probe}(file, node, {slot}) {{
            return Some(Issue {{ priority: {rank}, span }});
        }}""")
    return f"""use crate::check::observe;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{{Handle, Issue}};
use crate::parser::full::check_view::{{Header, Tag}};

fn owner(k: Tag) -> bool {{
    matches!(k, Tag::{plan["tag"]})
}}

pub(crate) fn {group.fun}(
    file: &SourceFile,
    node: Handle,
    info: &Header,
) -> Option<Issue> {{
    if owner(info.tag) {{
{chr(10).join(body)}
    }}
    None
}}
"""


def arm_proof(arm, rank, scope):
    probe, slot, role = arm["selector"], arm["slot"], arm["role"]
    pos = "decide" if probe == "inner_range" else "rfl"
    return f"""  apply observe.arm_spec (priority := {rank}#usize)
    (g := {scope}.group) (n := n) (read := observe.{probe} file h {slot}#usize)
  · decide
  · exact observe.{probe}_spec (slot := {slot}#usize) (role := "{role}") all incoming
      (by rw [on]; {pos})"""


def contextual_read(group):
    if group.rule == "generator_check":
        return ("(do let method ← check.method_check.check_method_check src file h info s; "
                "check.generator_check.check_generator_check file h info s method)")
    info = "" if group.rule in OWN_HEADER else " info"
    entry = " entry" if group.rule in WITH_SIBLINGS else ""
    return f"check.{group.rule}.{group.fun} src file h{info} s{entry}"


def header_binder(group, name="_"):
    if group.rule in OWN_HEADER:
        return ""
    return f"\n    {{info : check_view.Header}} ({name} : check_view.HeaderRel info n)"


def siblings_binder(group, name="_"):
    if group.rule not in WITH_SIBLINGS:
        return ""
    return (f"\n    (entry : Option check_stack.Siblings)"
            f" ({name} : ∀ e, entry = some e → e.Valid src file)")


def contract(group, contextual=False):
    if contextual:
        return f"""∀ {{src : Slice U8}} {{file : source_file.SourceFile}}
    {{kind : parser.full.file.FileKind}} {{f : Full.SourceFile (specSource src) kind.spec}}
    (_ : file.Valid (specSource src) kind f) {{h : check_stack.Handle}} {{n : Full.Node}}
    (_ : check_view.At (specSource src) file h n){header_binder(group)}
    {{s : check_stack.Stack}} {{fs : List Full.CheckCursor.Frame}}
    (_ : (check_view.projection (specSource src) file).Path s fs){siblings_binder(group)},
    {contextual_read(group)} ⦃ r => check_stack.AllHits r
      (Full.{group.scope}.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄"""
    ns = group.rust_ns.removeprefix("seedbed_typescript.") + ".plan"
    return f"""∀ {{src : Source}} {{file : source_file.SourceFile}}
    {{kind : parser.full.file.FileKind}} {{f : Full.SourceFile src kind.spec}}
    (_ : file.Valid src kind f) {{h : check_stack.Handle}} {{n : Full.Node}}
    (_ : check_view.At src file h n){header_binder(group)}
    (env : Full.CheckEnv) (path : List Full.Ancestor),
    {ns}.{group.fun} file h info ⦃ r => check_stack.AllHits r
      (Full.{group.scope}.group.entries.filterMap (Full.SyntaxCheck.issue env ⟨n, path⟩)) ⦄"""


def bridge(group, plan):
    ns = group.rust_ns + ".plan"
    fun = group.fun
    scope = "Full." + group.scope
    ranks = dict(group.rows)
    tag = plan["tag"]
    owner = tag[:1].lower() + tag[1:]
    reads = "\n".join(arm_proof(a, ranks[a["label"]], scope) for a in plan["arms"])
    return f"""import Proofs.TypeScript.Check.FullObserve
import Proofs.TypeScript.Parser.FullCheckComplete
import Spec.TypeScript.Full.Check{group.scope}
open Aeneas Aeneas.Std Result

namespace {ns}

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view
open Full.ChoicePlan

private theorem owner_eq (tag : Tag) : owner tag = ok (tag.view == .«{owner}») := by
  cases tag <;> rfl

theorem {fun}_using
    {{src : Source}} {{file : source_file.SourceFile}} {{h : Handle}} {{n : Full.Node}}
    (all : Complete src file) (incoming : At src file h n)
    {{info : Header}} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (path : List Full.Ancestor) :
    {fun} file h info ⦃ r => Reports {scope}.group r
      ({scope}.group.classifier env ⟨n, path⟩) ⦄ := by
  change {fun} file h info ⦃ r => Reports {scope}.group r
    (Full.{group.classifier} env ⟨n, path⟩) ⦄
  rw [← {plan["equation"]}, {fun}]
  simp only [owner_eq, hdr.tag, Std.bind_ok, Plan.run, {plan["plan"]}, beq_iff_eq]
  by_cases on : n.kind = .«{owner}»
  case neg =>
    simp only [on, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  simp only [on, ↓reduceIte]
{reads}
  exact (WP.spec_ok _).mpr .none

theorem {fun}_spec : {contract(group)} := by
  intro src file kind f valid h n incoming info hdr env path
  apply WP.spec_mono ({fun}_using (complete_file valid) incoming hdr env path)
  exact fun _ report => Reports.exact_hits {scope}.registered report

theorem fold_spec
    {{src : Source}} {{file : source_file.SourceFile}} {{h : Handle}} {{n : Full.Node}}
    (all : Complete src file) (incoming : At src file h n)
    {{info : Header}} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (path : List Full.Ancestor) :
    Implements env ⟨n, path⟩ {scope}.group.entries (fun best => do
      let hit ← {fun} file h info
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements {scope}.registered ({fun}_using all incoming hdr env path) prior

end {ns}
"""


def context_bridge(group):
    ns = group.rust_ns
    fun = group.fun
    scope = "Full." + group.scope
    own = group.rule in OWN_HEADER
    names, passed, gap = ("", "", " ") if own else (" info hdr", " hdr", "\n    ")
    siblings = " entry known" if group.rule in WITH_SIBLINGS else ""
    return f"""import Proofs.TypeScript.Check.Full{group.scope}Body
open Aeneas Aeneas.Std Result

namespace {ns}

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view

theorem {fun}_spec : {contract(group, True)} := by
  intro src file kind f valid h n incoming{names} s fs path{siblings}
  apply WP.spec_mono ({fun}_using valid incoming{passed} path{siblings})
  exact fun _ report => Reports.exact_hits {scope}.registered report

theorem fold_spec
    {{src : Slice U8}} {{file : source_file.SourceFile}}
    {{kind : parser.full.file.FileKind}} {{f : Full.SourceFile (specSource src) kind.spec}}
    (valid : file.Valid (specSource src) kind f) {{h : Handle}} {{n : Full.Node}}
    (incoming : At (specSource src) file h n){header_binder(group, "hdr")}{gap}{{s : Stack}} {{fs : List Full.CheckCursor.Frame}}
    (path : (projection (specSource src) file).Path s fs){siblings_binder(group, "known")} :
    Implements f.env ⟨n, Full.CheckCursor.path fs⟩ {scope}.group.entries (fun best => do
      let hit ← {contextual_read(group)}
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements {scope}.registered ({fun}_using valid incoming{passed} path{siblings}) prior

end {ns}
"""
