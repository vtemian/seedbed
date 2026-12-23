import Proofs.TypeScript.Parser.DriverConditionalTypeOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {check : Full.Node} {first tail : Initial.Derivation} {pos : Usize}

def Phase.kind : Phase → TokenKind
  | .Yes _ => .question
  | .Bound | .No _ _ => .colon

private def expected : Phase → token.TokenKind
  | .Yes _ => .Question
  | .Bound | .No _ _ => .Colon

private theorem separator_eq (phase : Phase) :
    separator phase = ok (expected phase) := by cases phase <;> rfl

private theorem separator_kind (phase : Phase) :
    specTokenKind (expected phase) = phase.kind := by cases phase <;> rfl

theorem Ready.arm_spec (h : Ready src s t head ctx check first tail pos)
    (phase : Phase) (k : Full.Node → Nat → Initial.Reply Full.Node)
    (after : NextProof src s t head ctx check first phase k) :
    accept src head phase (arm src t head phase pos) ⦃ next u =>
      goal src s head first tail
        (Initial.bindReply (Full.conditionalSeparatorReply (specSource src) ctx pos.val phase.kind)
          fun _ p => Initial.bindReply (Full.conditionalChild (specSource src) ctx
            (calls src head) (scope phase) p) k) next u ⦄ := by
  simp only [accept, arm, Std.bind_assoc, Full.conditionalSeparatorReply]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, separator_eq, kind_ne, separator_kind, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases hk : specTokenKind x.kind = phase.kind
    case neg =>
      have probe : head.q.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
      simp only [ite_eq_right hk, ↓reduceIte, probe]
      cases ctx.flags.typeProbe with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok]
        erw [WP.spec_ok]
        exact Delivers.done ⟨h.ext, rfl⟩
      | true =>
        simp only [↓reduceIte, Initial.bindReply_pure]
        exact h.operand_spec phase k after
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    apply WP.spec_bind (trace.Trace.trace_push_spec t.log x h.ext.2.1)
    rintro ⟨r, log⟩ hp
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok]
      erw [Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext,
        Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have more := full.Extends.append_log (s := t) hv ht
    have moved := h.move x.span.stop {tokens := [specToken x]} more bounds.1 bounds.2 (by simp [ht])
    simp only [goal, wrap_hit]
    exact moved.operand_spec phase k (after.grow more)

end seedbed_typescript.parser.driver.conditional_type
