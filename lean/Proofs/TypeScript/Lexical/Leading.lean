import Proofs.TypeScript.Lexical.Trivia
import Spec.TypeScript.Lexical.Leading
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.trivia

open Spec.TypeScript

def specLeading (result : alloc.vec.Vec token.Trivia × Usize) : List Trivia × Nat :=
  (result.1.val.map specTrivia, result.2.val)

private def prepend (items : List Trivia) :
    Except Diagnostic (List Trivia × Nat) → Except Diagnostic (List Trivia × Nat)
  | .error d => .error d
  | .ok (tail, stop) => .ok (items ++ tail, stop)

theorem scan_leading_loop_spec (src : Slice U8) (pos : Usize) (items : alloc.vec.Vec token.Trivia)
    (h : items.val.length ≤ pos.val) :
    scan_leading_loop src pos items ⦃ r =>
      specLex specLeading r =
        prepend (items.val.map specTrivia) (Initial.leading (specSource src) pos.val) ⦄ := by
  unfold scan_leading_loop
  step as ⟨piece, hp⟩
  rw [Initial.leading, ← hp]
  cases piece with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, prepend]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases opt with
    | none => simp [specLex, specLeading, prepend]
    | some t =>
      have ht : Initial.triviaStep (specSource src) pos.val = .ok (some (specTrivia t)) := hp.symm
      obtain ⟨_, hl, hh⟩ := Initial.triviaStep_progress ht
      change pos.val < t.span.stop.val at hl
      change t.span.stop.val ≤ (specSource src).length at hh
      have hlen : items.val.length < t.span.stop.val := Nat.lt_of_le_of_lt h hl
      have hm : (specSource src).length ≤ Usize.max := by simp [specSource]
      step with alloc.vec.Vec.push_spec items t (Nat.lt_of_lt_of_le hlen (Nat.le_trans hh hm))
        as ⟨next, hn⟩
      have hb : next.val.length ≤ t.span.stop.val := by simpa [hn] using hlen
      apply WP.spec_mono (scan_leading_loop_spec src t.span.stop next hb)
      intro r hr
      rw [hr, hn]
      cases he : Initial.leading (specSource src) t.span.stop.val <;>
        simp [specLex, specTrivia, specSpan, prepend, he]
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_leading_spec (src : Slice U8) (pos : Usize) :
    scan_leading src pos ⦃ r =>
      specLex specLeading r = Initial.leading (specSource src) pos.val ⦄ := by
  unfold scan_leading
  apply WP.spec_mono (scan_leading_loop_spec src pos _ (Nat.zero_le _))
  intro r hr
  rw [hr]
  cases Initial.leading (specSource src) pos.val <;> simp [prepend]

end seedbed_typescript.scanner.trivia
