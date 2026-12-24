import Proofs.TypeScript.Lexical.Scan
import Proofs.TypeScript.Lexical.ScanTerminator
import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckOperandRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operand

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperandCheck

theorem token_at_spec (src : Slice U8) (x : SourceFile) (pos : Usize) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    token_at src x pos ⦃ r => r.map specSpan = tokenAt env pos.val ⦄ := by
  rw [token_at, SourceFile.kind, Std.bind_ok]
  apply WP.spec_bind (parser.full.file.mode_spec x.source_kind)
  intro mode hm
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro result read
  simp only [specGoal] at read
  simp only [tokenAt, bytes, ← kind, hm, ← read]
  cases result <;> exact (WP.spec_ok _).mpr rfl

private theorem line_end_loop_spec (src : Slice U8) (stop fallback start : Usize) :
    line_end_loop src start stop fallback ⦃ pos =>
      pos.val = (firstBreak (specSource src) start.val stop.val).getD fallback.val ⦄ := by
  rw [line_end_loop]
  split
  next =>
    rw [firstBreak_next _ (by scalar_tac)]
    apply WP.spec_bind (scanner.space.scan_line_terminator_spec src start)
    intro found read
    rw [← read]
    cases found with
    | some => exact (WP.spec_ok _).mpr rfl
    | none =>
      simp only [core.option.Option.is_some, Option.isSome, Option.map_none, Bool.false_eq_true,
        ↓reduceIte]
      step as ⟨i, hi⟩
      rw [← hi]
      exact line_end_loop_spec src stop fallback i
  next =>
    rw [firstBreak_end _ (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by stop.val - start.val
decreasing_by scalar_decr_tac

theorem line_end_spec (src : Slice U8) (start stop fallback : Usize) :
    line_end src start stop fallback ⦃ pos =>
      pos.val = (firstBreak (specSource src) start.val stop.val).getD fallback.val ⦄ :=
  line_end_loop_spec src stop fallback start

end seedbed_typescript.check.operand
