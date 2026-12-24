import Proofs.TypeScript.Check.FullFlowBoundary
import Proofs.TypeScript.Check.FullFlowThrow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file
open Full.AbruptCheck hiding word boundary setter

structure Returns.Rel (r : Returns) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  outer : r.outside.map specSpan = outside.run env v
  block : r.in_static.map specSpan = inStatic.run env v
  value : r.setter.map specSpan = Full.AbruptCheck.setter.run env v

private theorem silence {v : Full.Visit} (env : Full.CheckEnv)
    (off : v.node.kind ≠ .returnStatement ∨ v.node.flags.ambient = true) :
    Returns.Rel ⟨none, none, none⟩ env v := by
  constructor <;> simp only [outside_run, static_run, setter_run, returned_off off, Option.map_none]

private theorem returning_eq (t : Tag) : returning t = ok (t.view == .returnStatement) := by
  cases t <;> rfl

private theorem static_block_eq (t : Option Tag) :
    static_block t = ok (t.map Tag.view == some .classStaticBlockDeclaration) := by
  cases t with
  | none => rfl
  | some tag => cases tag <;> rfl

private theorem setter_eq (t : Option Tag) :
    setter t = ok (t.map Tag.view == some .setAccessor) := by
  cases t with
  | none => rfl
  | some tag => cases tag <;> rfl

private theorem none_eq (t : Option Tag) :
    core.option.Option.is_none t = (t.map Tag.view == none) := by
  cases t <;> rfl

private theorem value_gate_eq (scope : Option Tag) (value : Bool) :
    value_gate scope value = ok ((scope.map Tag.view == some .setAccessor) && value) := by
  rw [value_gate, setter_eq, Std.bind_ok]
  cases scope.map Tag.view == some .setAccessor <;> rfl

private theorem choose_eq (gate : Bool) (span : Option text.Span) :
    choose gate span = ok (if gate then span else none) := by
  cases gate <;> rfl

private theorem project (gate : Bool) (span : Option text.Span) :
    (if gate then span else none).map specSpan =
      if gate then span.map specSpan else none := by
  cases gate <;> rfl

private theorem classify_spec (scope : Option Tag) (value : Bool) (range : Option text.Span)
    {v : Full.Visit} (env : Full.CheckEnv) (on : v.node.kind = .returnStatement)
    (allowed : v.node.flags.ambient = false)
    (scopeEq : scope.map Tag.view = Full.AbruptCheck.boundary v.path)
    (valueEq : value = (v.node.atRole "expression").isSome)
    (rangeEq : range.map specSpan = Full.AbruptCheck.word env v.node.span.start .kwReturn) :
    classify scope value range ⦃ r => r.Rel env v ⦄ := by
  simp only [classify, value_gate_eq, static_block_eq, none_eq, choose_eq, Std.bind_ok, WP.spec_ok]
  have first : (none != some Full.Kind.setAccessor) = true := rfl
  have second : (some Full.Kind.classStaticBlockDeclaration != some Full.Kind.setAccessor) = true :=
    rfl
  have third : (some Full.Kind.setAccessor != some Full.Kind.setAccessor) = false := rfl
  constructor <;>
    simp only [project, outside_run, static_run, setter_run, returned_on on allowed, scopeEq,
      valueEq, rangeEq, first, second, third, Bool.true_or, Bool.false_or, Bool.and_true]

theorem returns_spec (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    returns src x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [returns]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [returning_eq, hdr.tag, ambient_eq hdr, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .returnStatement
  · cases allowed : n.flags.ambient with
    | true =>
      simp only [on, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact (WP.spec_ok _).mpr (silence env (.inr allowed))
    | false =>
      simp only [on, ↓reduceIte, Bool.not_false]
      apply WP.spec_bind (boundary_spec all path)
      intro scope scopeEq
      apply WP.spec_bind (at_spec (k := 0#usize) (role := "expression") all node (by rw [on]; rfl))
      intro expr rel
      have value : core.option.Option.is_some expr = (n.atRole "expression").isSome := by
        generalize n.atRole "expression" = result at rel ⊢
        cases rel <;> rfl
      apply WP.spec_bind (word_spec src x info.span.start .KwReturn env bytes kind)
      intro range rangeEq
      exact classify_spec scope _ range env on allowed scopeEq value (by rw [← hdr.span]; exact rangeEq)
  · simp only [on, ↓reduceIte]
    exact (WP.spec_ok _).mpr (silence env (.inl on))

end seedbed_typescript.check.flow
