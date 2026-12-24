import Proofs.TypeScript.Lexical.Hex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.escape

open Spec.TypeScript

theorem hex_digits_loop_spec (src : Slice U8) (pos limit : Usize) (value : U32)
    (hv : value.val ≤ 0x10FFFF) :
    hex_digits_loop src pos limit value ⦃ r =>
      r.map specHex = hexDigits (specSource src) pos.val value.val limit.val ⦄ := by
  unfold hex_digits_loop
  split
  · rw [show limit.val = limit.val - 1 + 1 by scalar_tac, hexDigits]
    step as ⟨entry, he⟩
    rw [← he]
    cases entry with
    | none => simp [specHex]
    | some s =>
      simp only [Option.map_some, specByteStep]
      step as ⟨digit, hd⟩
      rw [← hd]
      cases digit with
      | none => simp [specHex]
      | some d =>
        have hlt : d.val < 16 := hexDigit_lt hd.symm
        step as ⟨prod, hp⟩
        step as ⟨n, hn⟩
        simp only [Option.map_some]
        split
        · rw [ite_eq_right (by scalar_tac)]
          simp
        · rw [ite_eq_left (by scalar_tac)]
          step as ⟨rest, hr⟩
          apply WP.spec_mono (hex_digits_loop_spec src s.next rest n (by scalar_tac))
          intro r h
          rw [h, hr, hn, hp]
  · rw [show limit.val = 0 by scalar_tac, hexDigits]
    simp [specHex]
termination_by limit.val
decreasing_by scalar_decr_tac

@[step]
theorem hex_digits_spec (src : Slice U8) (pos limit : Usize) :
    hex_digits src pos limit ⦃ r =>
      r.map specHex = hexDigits (specSource src) pos.val 0 limit.val ⦄ :=
  hex_digits_loop_spec src pos limit 0#u32 (by scalar_tac)

end seedbed_typescript.scanner.escape
