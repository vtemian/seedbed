import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.TypeCloseRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_close

open Spec.TypeScript

def Rel (src : Source) (pos : Nat) (_ : full.Parser) (stop : Usize) (right : Token)
    (q : Nat) : Prop :=
  right.span.stop = stop.val ∧ q = stop.val ∧ pos ≤ stop.val ∧ stop.val ≤ src.length

theorem required_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize)
    (kind : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) :
    required src s pos kind ⦃ r out => full.Post (Rel src.spec pos.val) s r out
      (Full.typeCloseRequired src.spec ctx pos.val (specTokenKind kind)) ⦄ := by
  unfold required Full.typeCloseRequired
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err =>
    erw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl]
    by_cases hr : specTokenKind right.kind = specTokenKind kind
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries s.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    have bounds := (reader.scan_valid (t := specToken right) hi.symm).1.1.bounds
    refine ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl, bounds⟩, ?_⟩
    simp [ht]

theorem read_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize)
    (kind : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (valid : pos.val ≤ src.spec.bytes.length) :
    read src s pos kind ctx.flags.typeProbe ⦃ r out => full.Post (Rel src.spec pos.val) s r out
      (Full.typeCloseReply src.spec ctx pos.val (specTokenKind kind)) ⦄ := by
  unfold read Full.typeCloseReply
  cases ctx.flags.typeProbe with
  | false => exact required_spec src s pos kind ctx hm h
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src pos .TypeDelimiter s.mode)
    intro item hi
    simp only [specGoal, ← hm] at hi
    rw [← hi]
    cases item with
    | Err =>
      erw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok right =>
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken right).kind = specTokenKind right.kind by rfl]
      by_cases hr : specTokenKind right.kind = specTokenKind kind
      · simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
        exact required_spec src s pos kind ctx hm h
      simp only [ite_eq_right hr, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl, Nat.le_refl _, valid⟩, by simp⟩

end seedbed_typescript.parser.driver.type_close
