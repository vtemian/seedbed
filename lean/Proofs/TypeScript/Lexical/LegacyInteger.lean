import Proofs.TypeScript.Lexical.Digits
import Spec.TypeScript.Lexical.LegacyInteger
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.decimal

open Spec.TypeScript

def specLegacy (run : LegacyInteger) : Spec.TypeScript.LegacyInteger :=
  ⟨run.stop.val, run.octal⟩

@[step]
theorem scan_legacy_integer_loop_spec (pos : Usize) (src : Slice U8) (octal : Bool) :
    scan_legacy_integer_loop pos src octal ⦃ r =>
      Spec.TypeScript.LegacyInteger.mk r.2.val r.1 =
        legacyTail pos.val octal ((specSource src).drop pos.val) ⦄ := by
  unfold scan_legacy_integer_loop
  step as ⟨x, hx⟩
  cases x with
  | none => simp [digits.read_empty hx.symm, legacyTail]
  | some d =>
    have hd : readByte (specSource src) pos.val = some (specByteStep d) := hx.symm
    obtain ⟨hb, hn⟩ := digits.read_step hd
    step as ⟨accept, ha⟩
    simp only [digits.specRadix] at ha
    rw [hb, legacyTail, ← ha]
    split
    · rw [← hn]
      cases octal with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.false_and]
        exact scan_legacy_integer_loop_spec d.next src false
      | true =>
        simp only [ite_true, Bool.true_and]
        step as ⟨next, he⟩
        rw [he]
        exact scan_legacy_integer_loop_spec d.next src _
    · simp
termination_by ((specSource src).drop pos.val).length
decreasing_by all_goals rw [hb]; simp

@[step]
theorem scan_legacy_integer_spec (src : Slice U8) (pos : Usize) :
    scan_legacy_integer src pos ⦃ r =>
      r.map specLegacy = legacyInteger (specSource src) pos.val ⦄ := by
  unfold scan_legacy_integer legacyInteger
  step as ⟨x, hx⟩
  cases x with
  | none => simp [digits.read_empty hx.symm]
  | some first =>
    have hf : readByte (specSource src) pos.val = some (specByteStep first) := hx.symm
    obtain ⟨hb, hn⟩ := digits.read_step hf
    rw [hb]
    simp [u8_eq_iff]
    split
    next hz =>
      rw [hz]
      step as ⟨y, hy⟩
      cases y with
      | none => simp [digits.read_empty hy.symm]
      | some second =>
        have hs : readByte (specSource src) first.next.val = some (specByteStep second) := hy.symm
        obtain ⟨hb', hn'⟩ := digits.read_step hs
        step as ⟨accept, ha⟩
        simp only [digits.specRadix] at ha
        simp only [hb', ← ha]
        split
        · step as ⟨octal, ho⟩
          step as ⟨oct, stop, hr⟩
          have he : second.next.val = pos.val + 2 := by rw [hn', hn]
          simpa [specLegacy, ← he, ho, digits.specRadix] using hr
        · simp
    next hz => split <;> simp_all

end seedbed_typescript.scanner.decimal
