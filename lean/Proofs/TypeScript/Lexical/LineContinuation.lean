import Proofs.TypeScript.Lexical.Line
import Proofs.TypeScript.Lexical.Literal
import Spec.TypeScript.Lexical.LineContinuation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

@[step]
theorem scan_line_continuation_spec (src : Slice U8) (pos : Usize) :
    scan_line_continuation src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.lineContinuation (specSource src) pos.val ⦄ := by
  unfold scan_line_continuation Spec.TypeScript.lineContinuation
  step as ⟨start, hs⟩
  rw [← hs]
  cases start with
  | none => simp
  | some next => exact scan_line_terminator_sequence_spec src next

end seedbed_typescript.scanner.string_escape
