import Spec.TypeScript.Full.ReadInput

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {pos : Nat} {mode : Mode} {goal : Goal}

theorem probe_bounds (mode : Mode) (hp : pos ≤ src.bytes.length) :
    pos ≤ probe src pos mode ∧ probe src pos mode ≤ src.bytes.length := by
  unfold probe Doc.Reader.probe
  cases hs : (Doc.Reader.mk mode src.entry).star src.bytes pos with
  | none => exact ⟨Nat.le_refl _, hp⟩
  | some t => exact (Initial.scan_valid (Doc.Reader.star_hit hs).1).1.1.bounds

theorem scan_probed {t : Token} (hn : goal ≠ .jsxChild)
    (hs : scan src pos goal mode = .ok t) :
    ∃ raw, Initial.scan src.bytes (probe src pos mode) goal mode = .ok raw ∧
      raw.span = t.span := by
  unfold scan Doc.Reader.scan at hs
  split at hs
  · contradiction
  next x got =>
    cases hs
    obtain ⟨pre, read⟩ := Doc.Reader.read_hit got
    rw [ite_eq_right hn] at pre
    rw [pre] at read
    exact ⟨x.raw, read, x.observable.2.1.symm⟩

theorem scan_error_probed {e : Diagnostic} (hn : goal ≠ .jsxChild)
    (hs : scan src pos goal mode = .error e) :
    Initial.scan src.bytes (probe src pos mode) goal mode = .error e := by
  unfold probe Doc.Reader.probe
  simp only [scan, Doc.Reader.scan, Doc.Reader.read, ite_eq_right hn] at hs
  cases he : Initial.scan src.bytes
      (Doc.shifted pos ((Doc.Reader.mk mode src.entry).star src.bytes pos)) goal mode with
  | error => rw [he] at hs; exact hs
  | ok => rw [he] at hs; cases hs

end Spec.TypeScript.Full.Read
