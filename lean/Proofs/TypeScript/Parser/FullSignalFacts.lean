import Proofs.TypeScript.Parser.FullSignalSpecial
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

variable {src : Source} {out : full.Table}

theorem Valid.name_view {t : Table} {table : full.Table} {i : NodeId} {v : Full.Node}
    (h : Valid src out t table) (hi : resolve table i = some v) :
    (lookup t i).useName.view out = (Full.FileSignal.inspect src v).masked := by
  rw [view_name, h i v hi]

theorem Valid.body_view {t : Table} {table : full.Table} {i : NodeId} {v : Full.Node}
    (h : Valid src out t table) (hi : resolve table i = some v) :
    (lookup t i).useBody.view out = (Full.FileSignal.inspect src v).hidden := by
  rw [view_body, h i v hi]

theorem optional_many (src : Source) (k : Full.Kind) (key : String)
    (xs : Option (Initial.Items Full.Node)) (mode : usage k key = .normal) :
    fields src k ((xs.toList.flatMap Initial.Items.values).map (Prod.mk key)) = optMany src xs := by
  cases xs with
  | none => rfl
  | some xs => simpa [optMany] using fields_many src k key xs.values mode

theorem neutral_named (src : Source) (k : Full.Kind) (key : String) (s : Span) (flags : Full.Flags)
    (h : usage k key = .masked) : Full.FileSignal.select (usage k key)
      (Full.FileSignal.inspect src (.mk s .identifier (.derived .nil) flags)) = .empty := by
  erw [h, inspect_mk]
  have named : ∀ (n : Full.Node), n.kind = .identifier → (tag src n).isName = true := by
    intro n key
    unfold tag
    rw [key]
    simp only []
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  simp only [Full.FileSignal.select, Full.FileSignal.Row.masked, assemble, named (.mk s .identifier (.derived .nil) flags) rfl,
    Full.Node.isImportMeta, Full.Fields.childRoles, fields_nil]
  rfl

theorem valid_optional {i : Option NodeId} {v : Option Full.Node}
    (hi : resolveOptional out i = some v) : i.isSome = v.isSome :=
  optional_present hi

theorem view_method (out : full.Table) (a : Bool) (x : Flow) :
    (if a then x else freeze x).view out =
      { x.view out with possible := a && (x.view out).possible } := by cases a <;> rfl

theorem view_param (out : full.Table) (a : Bool) (mods body : Flow) (yes : Bool) :
    (paramRow a mods body yes).view out =
    let f := (mods.view out).join (body.view out)
    (⟨{ f with possible := yes && f.possible }, body.view out, .plain, a, true, yes, false⟩ : ReadRow) := by
  simp only [paramRow, Row.view, Flow.view, Flow.combine, view_first, Full.FileSignal.Flow.join]
  rfl

theorem view_alias (out : full.Table) (a : Bool) (x : Flow) (r : Row) :
    (importAlias a x r).view out =
      ⟨{ (x.view out).join (r.view out).child with possible := false }, .empty, .exportable,
        a, true, false, decide ((r.view out).tag = .external)⟩ := by
  rw [importAlias, view_row, view_freeze, view_join, view_child]
  rfl

theorem as_external (n : Full.Node) :
    decide ((Full.FileSignal.inspect src n).tag = .external) =
      (n.kind == .externalModuleReference) := by
  change decide (tag src n = .external) = _
  unfold tag
  cases n.kind <;> try rfl
  simp only []
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem as_this (n : Full.Node) :
    decide ((Full.FileSignal.inspect src n).tag = .thisName) = n.identifierIs src "this" := by
  change decide (tag src n = .thisName) = _
  unfold tag Full.Node.identifierIs
  cases n.kind <;> try rfl
  simp only []
  by_cases h : replayName src n.span.start n.span.stop = some (Initial.ascii "this")
  · rw [h]; rfl
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    split <;> first | rfl | (split <;> rfl)

theorem as_meta (n : Full.Node) :
    decide ((Full.FileSignal.inspect src n).tag = .metaName) = n.identifierIs src "meta" := by
  change decide (tag src n = .metaName) = _
  unfold tag Full.Node.identifierIs
  cases n.kind <;> try rfl
  generalize replayName src n.span.start n.span.stop = word
  by_cases h : word = some (Initial.ascii "this")
  · rw [h]; rfl
  · by_cases eq : word = some (Initial.ascii "meta")
    · rw [eq]; rfl
    simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

theorem as_defer (n : Full.Node) :
    decide ((Full.FileSignal.inspect src n).tag = .deferName) = n.identifierIs src "defer" := by
  change decide (tag src n = .deferName) = _
  unfold tag Full.Node.identifierIs
  cases n.kind <;> try rfl
  generalize replayName src n.span.start n.span.stop = word
  by_cases h : word = some (Initial.ascii "this")
  · rw [h]; rfl
  by_cases eq : word = some (Initial.ascii "meta")
  · rw [eq]; rfl
  simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr eq,
    Bool.false_eq_true, ↓reduceIte]
  cases word == some (Initial.ascii "defer") <;> rfl

theorem single_modifier (src : Source) (pos : Nat) (x : Option Full.Node) :
    optMany src (x.map (Full.arrowSingleton pos)) =
      optFlow x (fun n => (Full.FileSignal.inspect src n).child) := by
  cases x with
  | none => rfl
  | some x => exact Full.FileSignal.Flow.join_empty _

theorem arrow_parameter (src : Source) (pos : Nat) (x : Full.Node) :
    many src (Full.arrowSingleton pos x).values = (Full.FileSignal.inspect src x).child :=
  Full.FileSignal.Flow.join_empty _

end seedbed_typescript.parser.full.file_module
