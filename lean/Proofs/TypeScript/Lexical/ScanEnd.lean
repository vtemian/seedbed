import Proofs.TypeScript.Lexical.Resume
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

theorem scan_at_end (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode)
    (hp : pos.val = src.length) :
    scan src pos goal mode ⦃ r => ∃ t, r = .Ok t ∧ t.kind = .Eof ∧ t.span = ⟨pos, pos⟩ ∧
      t.goal = goal ∧ t.leading.val = [] ∧ t.flags = ⟨false, false⟩ ⦄ := by
  apply WP.spec_mono (scan_correct src pos goal mode)
  intro r hr
  have hl : (specSource src).length = pos.val := by simp [specSource, hp]
  have he := Initial.scan_at_end (specSource src) (specGoal goal) (specMode mode)
  rw [hl] at he
  let eof : token.Token := ⟨.Eof, ⟨pos, pos⟩, alloc.vec.Vec.new _, goal, ⟨false, false⟩⟩
  have h : specScan r = .ok (specToken eof) := hr.trans he
  cases r with
  | Err => cases h
  | Ok t =>
    have ht : t = eof := specToken_injective (ScanResult.ok.inj h)
    exact ⟨eof, by rw [ht], rfl, rfl, rfl, rfl, rfl⟩

end seedbed_typescript.scanner
