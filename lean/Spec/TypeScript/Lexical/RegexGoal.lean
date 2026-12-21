import Spec.TypeScript.Lexical.NormalKind

namespace Spec.TypeScript.Initial

variable {src : Source} {pos stop : Nat} {mode : Mode} {kind : TokenKind}

private theorem not_slash {first : ByteStep}
    (hp : punctuatorAfter src first mode = some (kind, stop))
    (h1 : kind ≠ .slash) (h2 : kind ≠ .slashAssign) : first.value ≠ 47 := by
  intro he
  obtain ⟨before, e, after, hs, hit, _⟩ := List.findSome?_eq_some_iff.mp hp
  have hm : e ∈ punctuatorTails first.value := by rw [hs]; simp
  obtain ⟨_, ht, heq⟩ := Option.bind_eq_some_iff.mp hit
  split at heq
  · cases e
    cases heq
    simp [he, punctuatorTails, h1, h2] at hm
  · contradiction

private theorem regex_symbol {first : ByteStep}
    (hs : symbol src pos first .normal mode = .ok (kind, stop))
    (h1 : kind ≠ .slash) (h2 : kind ≠ .slashAssign) :
    ∃ k q, symbol src pos first .regex mode = .ok (k, q) ∧ (k = kind ∨ k = .greater) := by
  cases hp : punctuatorAfter src first mode with
  | none => simp [symbol, hp] at hs
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [symbol, hp, contextualHit, splitPunctuator] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hn := not_slash hp h1 h2
    simp [symbol, hn, hp, contextualHit, splitPunctuator]
    split <;> simp
    grind

private theorem regex_lexeme {flags : TokenFlags}
    (hs : lexeme src pos .normal mode = .ok (kind, stop, flags))
    (h1 : kind ≠ .slash) (h2 : kind ≠ .slashAssign) :
    ∃ k q, lexeme src pos .regex mode = .ok (k, q, flags) ∧ (k = kind ∨ k = .greater) := by
  unfold lexeme at hs ⊢
  cases hb : readByte src pos with
  | none => exact ⟨kind, stop, by rw [hb] at hs; exact hs, .inl rfl⟩
  | some first =>
    rw [hb] at hs
    dsimp only at hs ⊢
    split at hs <;> rename_i h
    · exact ⟨kind, stop, by rw [ite_eq_left h]; exact hs, .inl rfl⟩
    rw [ite_eq_right h]
    split at hs <;> rename_i h
    · exact ⟨kind, stop, by rw [ite_eq_left h]; exact hs, .inl rfl⟩
    rw [ite_eq_right h]
    have ht : templateLead first.value .regex = templateLead first.value .normal := rfl
    rw [ht]
    split at hs <;> rename_i h
    · exact ⟨kind, stop, by rw [ite_eq_left h]; exact hs, .inl rfl⟩
    rw [ite_eq_right h]
    split at hs <;> rename_i h
    · exact ⟨kind, stop, by rw [ite_eq_left h]; exact hs, .inl rfl⟩
    rw [ite_eq_right h]
    unfold Except.map at hs
    split at hs
    · contradiction
    next pair he =>
      obtain ⟨_, _⟩ := pair
      cases hs
      obtain ⟨k, q, hk, ha⟩ := regex_symbol he h1 h2
      exact ⟨k, q, by rw [hk]; rfl, ha⟩

theorem scan_regex_of_normal {src : Source} {pos : Nat} {mode : Mode} {t : Token}
    (hs : scan src pos .normal mode = .ok t) (h1 : t.kind ≠ .slash) (h2 : t.kind ≠ .slashAssign) :
    ∃ u, scan src pos .regex mode = .ok u ∧ (u.kind = t.kind ∨ u.kind = .greater) := by
  simp [scan, scanLeading, goalLexeme] at hs ⊢
  split at hs
  · contradiction
  next hp =>
    rw [ite_eq_right hp]
    split at hs
    · contradiction
    next items start hl =>
      split at hs
      · contradiction
      next kind stop flags he =>
        cases hs
        obtain ⟨k, q, hk, ha⟩ := regex_lexeme he h1 h2
        exact ⟨⟨k, ⟨start, q⟩, items, .regex, flags⟩, by rw [hk], ha⟩

theorem scan_regex_miss {t : Token} (hs : scan src pos .normal mode = .ok t)
    (h1 : t.kind ≠ .slash) (h2 : t.kind ≠ .slashAssign) :
    ∃ u, scan src pos .regex mode = .ok u ∧ u.kind ≠ .regex := by
  obtain ⟨u, hu, he⟩ := scan_regex_of_normal hs h1 h2
  refine ⟨u, hu, ?_⟩
  rcases he with h | h <;> rw [h]
  · exact scan_normal_ne_regex hs
  · decide

example : scan (ascii " >>=") 0 .normal .tsx =
    .ok ⟨.rightShiftAssign, ⟨1, 4⟩, [⟨.space, ⟨0, 1⟩⟩], .normal, .plain⟩ := by decide +kernel
example : scan (ascii " >>=") 0 .regex .tsx =
    .ok ⟨.greater, ⟨1, 2⟩, [⟨.space, ⟨0, 1⟩⟩], .regex, .plain⟩ := by decide +kernel
example : scan (ascii "/*x*/ /=") 0 .normal .tsx =
    .ok ⟨.slashAssign, ⟨6, 8⟩, [⟨.blockComment false, ⟨0, 5⟩⟩, ⟨.space, ⟨5, 6⟩⟩], .normal, .plain⟩ :=
  by decide +kernel
example : scan (ascii "/*x*/ /=") 0 .regex .tsx =
    .error ⟨.unterminatedRegex, 6⟩ := by decide +kernel
example : scan (ascii "/=a/g") 0 .regex .tsx =
    .ok ⟨.regex, ⟨0, 5⟩, [], .regex, .plain⟩ := by decide +kernel

end Spec.TypeScript.Initial
