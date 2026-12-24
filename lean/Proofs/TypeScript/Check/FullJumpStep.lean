import Proofs.TypeScript.Check.FullJumpKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Fault.view : Fault → Full.JumpFault
  | .UnboundBreak => .unboundBreak
  | .UnboundContinue => .unboundContinue
  | .CrossFunction => .crossFunction
  | .BreakTarget => .breakTarget
  | .ContinueTarget => .continueTarget

def Transition.view : Transition → Full.JumpCheck.Transition
  | .Done f => .done (f.map Fault.view)
  | .More loop => .more loop

theorem fallback_spec (b named : Bool) :
    fallback b named ⦃ f => f.view = Full.JumpCheck.fallback b named ⦄ := by
  cases b <;> cases named <;> exact (WP.spec_ok _).mpr rfl

private theorem pass_spec (tag : Tag) (b named : Bool) :
    pass tag b named ⦃ r => r.view = Full.JumpCheck.pass tag.view b named ⦄ := by
  simp only [pass, iteration_eq, switch_eq, Std.bind_ok, Full.JumpCheck.pass]
  cases b <;> cases named <;> cases tag.view.iteration <;>
    cases tag.view == .switchStatement <;> exact (WP.spec_ok _).mpr rfl

theorem key_is_some {src : Slice U8} {k : Option check_keys.Key}
    {label : Option Full.JumpCheck.Name} (known : check_keys.Valid src k label) :
    core.option.Option.is_some k = label.isSome := by
  cases known <;> rfl

theorem step_spec (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {tag : Tag} (eq : tag.view = n.kind)
    (q : Query) {label : Option Full.JumpCheck.Name}
    (known : check_keys.Valid src q.label label) :
    step src x h tag q ⦃ r => r.view =
      Full.JumpCheck.step (specSource src) q.continuing label q.iteration n ⦄ := by
  simp only [step, flow.is_boundary_eq, labeled_eq, eq, Std.bind_ok, Full.JumpCheck.step]
  cases n.kind.jumpBoundary with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    cases n.kind == .labeledStatement with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, key_is_some known]
      rw [← eq]
      exact pass_spec tag q.continuing label.isSome
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (same_spec all node known)
      rintro _ rfl
      cases Full.JumpCheck.matchesKey (specSource src) label n <;>
        cases q.continuing <;> cases q.iteration <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.jump
