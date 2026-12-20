import Spec.TypeScript.Lexical.Escape

namespace Spec.TypeScript

theorem hexDigits_value {src : Source} {pos value limit : Nat} {r : HexRun}
    (h : hexDigits src pos value limit = some r) :
    ∃ digits : List Nat,
      ((src.drop pos).take digits.length).mapM hexDigit = some digits ∧
      (∀ d ∈ digits, d < 16) ∧
      r.value = digits.foldl (fun n d => n * 16 + d) value ∧
      r.next = pos + digits.length ∧ digits.length ≤ limit ∧
      (digits.length = limit ∨ src[r.next]?.bind hexDigit = none) := by
  induction limit generalizing pos value with
  | zero =>
    rw [hexDigits] at h
    cases h
    exact ⟨[], by simp⟩
  | succ limit ih =>
    rw [hexDigits] at h
    split at h
    next hb =>
      cases h
      simp [readByte] at hb
      exact ⟨[], by simp [hb]⟩
    next step hb =>
      obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.mp hb
      split at h
      next hd =>
        cases h
        exact ⟨[], by simp [he, hd]⟩
      next d hd =>
        dsimp only at h
        split at h
        · obtain ⟨digits, hm, hl, hv, hn, hlen, hs⟩ := ih h
          obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp he
          refine ⟨d :: digits, ?_, ?_, hv, ?_, Nat.succ_le_succ hlen, ?_⟩
          · rw [List.drop_eq_getElem_cons hp, List.length_cons, List.take_succ_cons, List.mapM_cons]
            simp [hd, hm]
          · exact List.forall_mem_cons.mpr ⟨hexDigit_lt hd, hl⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1] using hn
          · simpa using hs
        · contradiction

end Spec.TypeScript
