import Proofs.TypeScript.Check.FullIndexModifiers
import Spec.TypeScript.Full.CheckIndexRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.index

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

inductive Diagnostic : Option Issue → Full.IndexCheck.Problem → Prop
  | none : Diagnostic none none
  | some {i : Issue} {s : Span} {k : Full.IndexCheck.Fault}
      (rank : i.priority.val = k.priority) (span : specSpan i.span = s) :
      Diagnostic (some i) (some (k, s))

variable {src : Source} {file : SourceFile} {h p : Handle} {n param : Full.Node}

private theorem tail_spec (all : Complete src file) (incoming : At src file h n)
    (on : n.kind = .indexSignature) (present : At src file p param) (key : text.Span) :
    tail file h p key ⦃ r => Diagnostic r (Full.IndexCheck.tail n param (specSpan key)) ⦄ := by
  rw [tail, Full.IndexCheck.tail]
  apply WP.spec_bind (roles.read_spec (key := 5#usize) (role := "questionToken") all present rfl)
  intro r rel
  generalize param.atRole "questionToken" = q at rel ⊢
  cases rel with
  | some seen => exact (WP.spec_ok _).mpr (.some rfl seen.span)
  | none =>
    apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all present rfl)
    intro init hi
    unfold Full.Node.hasRole
    generalize param.atRole "initializer" = value at hi ⊢
    cases hi with
    | some init => exact (WP.spec_ok _).mpr (.some rfl rfl)
    | none =>
      apply WP.spec_bind (roles.first_spec (key := 6#usize) (role := "type") all present rfl)
      intro ty ht
      generalize param.atRole "type" = pt at ht ⊢
      cases ht with
      | none => exact (WP.spec_ok _).mpr (.some rfl rfl)
      | some found =>
        apply WP.spec_bind (at_spec (k := 2#usize) (role := "type") all incoming (by rw [on]; rfl))
        intro result body
        generalize n.atRole "type" = out at body ⊢
        cases body with
        | some => exact (WP.spec_ok _).mpr .none
        | none =>
          apply WP.spec_bind (all.header incoming)
          rintro _ ⟨_, rfl, owner⟩
          exact (WP.spec_ok _).mpr (.some rfl owner.span)

theorem parameter_spec (all : Complete src file) (incoming : At src file h n)
    (on : n.kind = .indexSignature) (present : At src file p param) (count : Usize) :
    parameter file h p count ⦃ r =>
      Diagnostic r (Full.IndexCheck.checkParam n param (count.val == 1)) ⦄ := by
  rw [parameter, Full.IndexCheck.checkParam]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all present rfl)
  intro r rel
  generalize param.atRole "name" = key at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info nameNode seen =>
    simp only
    split
    next many =>
      have ne : count.val ≠ 1 := by scalar_tac
      rw [beq_eq_false_iff_ne.mpr ne]
      exact (WP.spec_ok _).mpr (.some rfl seen.span)
    have eq : count.val = 1 := by scalar_tac
    rw [beq_iff_eq.mpr eq]
    apply WP.spec_bind (roles.read_spec (key := 3#usize) (role := "dotDotDotToken") all present rfl)
    intro found dots
    generalize param.atRole "dotDotDotToken" = rest at dots ⊢
    cases dots with
    | some mark => exact (WP.spec_ok _).mpr (.some rfl mark.span)
    | none =>
      apply WP.spec_bind (bad_spec all present .Parameter)
      intro modifier badModifier
      change roles.Viewed modifier (Full.IndexCheck.bad param .parameter) at badModifier
      generalize Full.IndexCheck.bad param .parameter = problem at badModifier ⊢
      cases badModifier with
      | some => exact (WP.spec_ok _).mpr (.some rfl seen.span)
      | none =>
        have later := tail_spec all incoming on present info.span
        rw [seen.span] at later
        exact later

end seedbed_typescript.check.index
