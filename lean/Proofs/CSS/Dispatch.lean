import Proofs.CSS.Head
import Proofs.CSS.Row
import Spec.CSS.Action
open Aeneas Aeneas.Std Result

namespace seedbed_css

def specAction : dispatch.CssAction → Spec.CSS.Action
  | .Shift => .shift
  | .Close => .close
  | .CloseBlock => .closeBlock
  | .EndAtRule => .endAtRule
  | .Separator => .separator
  | .Value => .value
  | .Priority => .priority
  | .Start => .start

namespace dispatch

private theorem branch_index (a : row.CssBranch) :
    a.read_discriminant.val = (specBranch a).ctorIdx := by
  cases a <;> simp [row.CssBranch.read_discriminant, specBranch] <;> rfl

theorem branch_eq (a b : row.CssBranch) :
    row.CssBranch.Insts.CoreCmpPartialEqCssBranch.eq a b = ok (specBranch a == specBranch b) := by
  unfold row.CssBranch.Insts.CoreCmpPartialEqCssBranch.eq
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq, IScalar.eq_equiv, branch_index, branch_index, Int.ofNat_inj]
  have inv : Function.LeftInverse Spec.CSS.Branch.ofNat Spec.CSS.Branch.ctorIdx :=
    Spec.CSS.Branch.ofNat_ctorIdx
  exact inv.injective.eq_iff

@[step]
theorem branch_eq_spec (a b : row.CssBranch) :
    row.CssBranch.Insts.CoreCmpPartialEqCssBranch.eq a b ⦃ r => r = (specBranch a == specBranch b) ⦄ := by
  simp [branch_eq]

private theorem kind_eq (a b : token.CssKind) :
    token.CssKind.Insts.CoreCmpPartialEqCssKind.eq a b = ok (specKind a == specKind b) := by
  simpa only [token.CssKind.Insts.CoreCmpPartialEqCssKind.eq, WP.spec_ok, Result.ok.injEq] using
    head.kind_eq_spec a b

@[step]
theorem component_close_spec (top : row.CssBranch) :
    component_close top ⦃ r => r.map specKind = Spec.CSS.componentClose (specBranch top) ⦄ := by
  cases top <;> exact (WP.spec_ok _).mpr rfl

private theorem nested_body_eq (top parent : row.CssBranch) :
    nested_body top parent = ok (Spec.CSS.nestedBody (specBranch top) (specBranch parent)) := by
  cases top <;> simp only [nested_body, branch_eq, Std.bind_ok] <;> rfl

private theorem trivia_eq (k : token.CssKind) :
    priority.trivia k = ok (Spec.CSS.trivia (specKind k)) := by
  cases k <;> rfl

private theorem and_ok (a b : Bool) : (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

private theorem or_ok (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by
  cases a <;> rfl

private theorem unless_ok (a b : Bool) : (if a then ok false else ok b) = ok (!a && b) := by
  cases a <;> rfl

private theorem not_marker (a b : Bool) : decide (¬ (a || b) = true) = (!a && !b) := by
  cases a <;> cases b <;> rfl

@[step]
theorem action_spec (top parent : row.CssBranch) (k : token.CssKind) :
    action top parent k ⦃ r => specAction r =
      Spec.CSS.action (specBranch top) (specBranch parent) (specKind k) ⦄ := by
  unfold action Spec.CSS.action
  step as ⟨close, hc⟩
  rw [← hc]
  cases close with
  | some c =>
    simp only [Option.map_some, kind_eq, Std.bind_ok]
    split <;> simp [*, specAction]
  | none =>
    simp only [Option.map_none, nested_body_eq, kind_eq, branch_eq, trivia_eq, Std.bind_ok,
      and_ok, or_ok, unless_ok, not_marker, Bool.and_assoc, bne, specKind, specBranch]
    split_ifs <;> exact (WP.spec_ok _).mpr rfl

@[step]
theorem open_group_spec (top : row.CssBranch) (k : token.CssKind) :
    open_group top k ⦃ r => r.map specBranch = Spec.CSS.openGroup (specBranch top) (specKind k) ⦄ := by
  cases k <;> simp [open_group, Spec.CSS.openGroup, specKind]
  all_goals cases top <;> simp [specBranch]

end dispatch
end seedbed_css
