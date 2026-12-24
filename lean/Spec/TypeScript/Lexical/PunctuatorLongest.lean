import Spec.TypeScript.Lexical.Punctuator

namespace Spec.TypeScript

variable {src : Source} {pos stop endPos : Nat} {mode : Mode} {kind other : TokenKind}

theorem spellsPunctuator_iff : SpellsPunctuator src pos mode kind stop ↔
    ∃ first e, readByte src pos = some first ∧ e ∈ punctuatorTails first.value ∧
      punctuatorTail src first.next mode e = some (kind, stop) := by
  constructor
  · rintro ⟨bs, hm, he, hg⟩
    cases bs with
    | nil =>
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_map.mp h
      cases h
    | cons b bs =>
      rw [matchBytes] at he
      obtain ⟨first, hr, ht⟩ := Option.bind_eq_some_iff.mp he
      split at ht
      next hb =>
        subst b
        exact ⟨first, (kind, bs), hr, ordinaryPunctuators_iff.mp hm, by simp [punctuatorTail, ht, hg]⟩
      · contradiction
  · rintro ⟨first, ⟨k, bs⟩, hr, hm, ht⟩
    obtain ⟨q, hq, ht⟩ := Option.bind_eq_some_iff.mp ht
    split at ht
    next hg =>
      cases ht
      exact ⟨first.value :: bs, ordinaryPunctuators_iff.mpr hm, by simp [matchBytes, hr, hq], hg⟩
    · contradiction

theorem punctuator_longest (h : punctuator src pos mode = some (kind, stop))
    (hm : SpellsPunctuator src pos mode other endPos) : endPos ≤ stop := by
  obtain ⟨first, e, hr, hem, he⟩ := spellsPunctuator_iff.mp hm
  simp only [punctuator, hr, punctuatorAfter] at h
  obtain ⟨before, hit, after, hs, hh, misses⟩ := List.findSome?_eq_some_iff.mp h
  have ho := (punctuatorTails_ordered first.value).1
  rw [hs] at ho hem
  have hl : e.2.length ≤ hit.2.length := by
    rcases List.mem_append.mp hem with hb | ha
    · rw [misses e hb] at he
      contradiction
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_refl _
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 e ha
  obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b, hb, hh⟩ := Option.bind_eq_some_iff.mp hh
  split at he <;> try contradiction
  split at hh <;> try contradiction
  cases he
  cases hh
  rw [(matchBytes_bounds ha).1, (matchBytes_bounds hb).1]
  exact Nat.add_le_add_left hl _

theorem punctuator_none_iff (src : Source) (pos : Nat) (mode : Mode) :
    punctuator src pos mode = none ↔ ∀ kind stop, ¬ SpellsPunctuator src pos mode kind stop := by
  cases h : readByte src pos with
  | none => simp [punctuator, h, spellsPunctuator_iff]
  | some first =>
    simp only [punctuator, h, Option.bind_apply, Option.bind_some, punctuatorAfter, spellsPunctuator_iff]
    rw [List.findSome?_eq_none_iff]
    constructor
    · rintro hn k q ⟨step, e, he, hm, ht⟩
      cases he
      rw [hn e hm] at ht
      contradiction
    · intro hn e he
      cases ht : punctuatorTail src first.next mode e with
      | none => rfl
      | some x => exact False.elim (hn x.1 x.2 ⟨first, e, rfl, he, ht⟩)

end Spec.TypeScript
