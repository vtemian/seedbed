import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.InitializerRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

theorem missing_expression_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t) {depth : Nat} :
    missing_expression src t pos ⦃ next => Delivers src depth (nodePost src s
      (Full.missingExpressionReply src.spec ctx pos.val)) next t ⦄ := by
  unfold missing_expression Full.missingExpressionReply
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal t.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, beq_iff_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Eof = .eof by rfl]
    by_cases he : specTokenKind x.kind = .eof
    · simp [he, failed]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    · simp [he, failed]
      apply Delivers.done
      exact ⟨ext, rfl⟩

end seedbed_typescript.parser.driver
