import Proofs.TypeScript.Lexical.Utf8Width
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.utf8

open Spec.TypeScript

@[step]
theorem scan_utf8_sequence_spec (src : Slice U8) (pos : Usize) :
    scan_utf8_sequence src pos ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = utf8Sequence (specSource src) pos.val ⦄ := by
  unfold scan_utf8_sequence utf8Sequence
  step as ⟨entry, hs⟩
  cases entry with
  | none =>
    have he : (specSource src)[pos.val]? = none := by simpa [readByte] using hs.symm
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp he), Spec.Lexical.decode_nil]
    simp
  | some first =>
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hs.symm
    simp [specByteStep] at he
    obtain ⟨hp, heq⟩ := List.getElem?_eq_some_iff.mp hb
    have hlen : pos.val < src.length := by
      have hh := hp
      simp only [specSource, List.length_map] at hh
      scalar_tac
    have hf : first.value.val = (specSource src).getD pos.val 0 := by
      simp [List.getD_eq_getElem?_getD, hb, he.1]
    simp only
    split
    · have hlt : b < 0x80 := by scalar_tac
      rw [List.drop_eq_getElem_cons hp, heq, Spec.Lexical.decode_ascii _ _ hlt]
      have := core.convert.num.FromU32U8.from_val_eq first.value
      simp [lift, this, he.1]
    repeat' split
    all_goals first
      | (apply decode_two_eq src pos first.value hlen hf <;> scalar_tac)
      | (apply decode_three_eq src pos first.value hlen hf <;> scalar_tac)
      | (apply decode_four_eq src pos first.value hlen hf <;> scalar_tac)
      | (simp only [WP.spec_ok, Option.map_none]
         refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
         simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
         scalar_tac)

end seedbed_typescript.scanner.utf8
