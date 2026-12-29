import Proofs.Rust.Validation
import Spec.Rust.Source
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem bom_iff (src : Source) :
    decodeAt src 0 = some (0xFEFF, 3) ↔ src.take 3 = [0xEF, 0xBB, 0xBF] := by
  rw [decodeAt_some, List.drop_zero, List.prefix_iff_eq_take]
  have hs : Lexical.scalar_value 0xFEFF = true := by decide
  have hb : Lexical.utf8 0xFEFF = [0xEF, 0xBB, 0xBF] := by decide
  simp [hs, hb, eq_comm]

theorem sourceStart_ok {src : Source} {start : Nat} :
    sourceStart src = .ok start ↔ encoded src ∧
      start = (if src.take 3 = [0xEF, 0xBB, 0xBF] then 3 else 0) := by
  rw [← validateUtf8_ok]
  cases h : validateUtf8 src <;> simp [sourceStart, h, eq_comm]

theorem sourceStart_error {src : Source} {pos : Nat} :
    sourceStart src = .error pos ↔ validateUtf8 src = some pos := by
  cases h : validateUtf8 src <;> simp [sourceStart, h]

theorem sourceStart_bounds {src : Source} {start : Nat} (h : sourceStart src = .ok start) :
    start ≤ src.length := by
  rw [(sourceStart_ok.mp h).2]
  split
  next hb =>
    have hl := congrArg List.length hb
    simp only [List.length_take, List.length_cons, List.length_nil] at hl
    scalar_tac
  · exact Nat.zero_le _

theorem sourceStart_encoded {src : Source} {start : Nat} (h : sourceStart src = .ok start) :
    encoded (src.drop start) := by
  obtain ⟨⟨cs, hv, rfl⟩, hs⟩ := sourceStart_ok.mp h
  rw [hs]
  split
  next hb =>
    have hd := (bom_iff _).mpr hb
    cases cs with
    | nil => simp at hb
    | cons c cs =>
      have hv' := hv c (by simp)
      simp only [decodeAt, List.drop_zero, List.flatMap_cons] at hd
      rw [Lexical.decode_of_prefix _ c hv' (List.prefix_append _ _)] at hd
      have hw := (Prod.mk.inj (Option.some.inj hd)).2
      rw [List.flatMap_cons, ← hw, List.drop_left]
      exact ⟨cs, fun x hx => hv x (by simp [hx]), rfl⟩
  · rw [List.drop_zero]
    exact ⟨cs, hv, rfl⟩

end Spec.Rust

namespace seedbed_rust.input

open Spec.Rust

def specStart : core.result.Result Usize Usize → Except Nat Nat
  | .Ok i => .ok i.val
  | .Err i => .error i.val

@[step]
theorem source_start_spec (src : Slice U8) :
    source_start src ⦃ r => specStart r = sourceStart (specSource src) ⦄ := by
  unfold source_start sourceStart
  step as ⟨valid, hv⟩
  simp only [← hv, ← bom_iff]
  cases valid with
  | Err pos => simp [specStart, utf8.specValidation]
  | Ok u =>
    cases u
    simp only [utf8.specValidation]
    step as ⟨first, hd⟩
    have h : decodeAt (specSource src) 0 = first.map (fun p => (p.1.val, p.2.val)) := hd.symm
    simp only [h]
    cases first with
    | none => simp [specStart]
    | some p =>
      obtain ⟨c, width⟩ := p
      by_cases hc : c = 65279#u32
      · have he : c.val = 0xFEFF := by rw [hc]; rfl
        have hw : width.val = 3 := by
          have eq := (decodeAt_some.mp h).2.2
          rw [he] at eq
          exact eq
        simp [specStart, hc, hw]
      · have he : c.val ≠ 0xFEFF := fun e => hc (UScalar.eq_of_val_eq e)
        simp [specStart, hc, he]

end seedbed_rust.input
