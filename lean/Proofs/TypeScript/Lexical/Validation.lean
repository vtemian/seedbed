import Proofs.TypeScript.Lexical.Character

namespace Spec.TypeScript

theorem validateUtf8_step (src : Source) (pos : Nat) :
    validateUtf8 src pos =
      match sourceCharacter src pos with
      | .error d => some d
      | .eof => none
      | .scalar _ next => validateUtf8 src next := by
  by_cases hlo : src.length < pos
  · simp [sourceCharacter, validateUtf8, hlo]
  · by_cases hne : pos = src.length
    · subst pos
      simp [sourceCharacter, validateUtf8, utf8End, Lexical.characters, Lexical.characters.go]
    · cases h : utf8Sequence src pos with
      | none =>
        have he := Lexical.characters_of_decode_none (src.drop pos) h
        simp [sourceCharacter, validateUtf8, hlo, utf8End, he, hne, h]
      | some step =>
        obtain ⟨value, width⟩ := step
        have hn := (utf8Sequence_bounds h).2.2
        have he := Lexical.characters_of_decode (src.drop pos) value width h
        have eq : utf8End src pos = utf8End src (pos + width) := by
          simp [utf8End, he, List.drop_drop, Nat.add_assoc]
        simp [sourceCharacter, validateUtf8, hlo, h, hne, Nat.not_lt_of_ge hn, eq]

inductive Utf8Prefix (src : Source) : Nat → Nat → Prop
  | empty (pos : Nat) : Utf8Prefix src pos pos
  | cons {pos value next stop}
      (first : sourceCharacter src pos = .scalar value next)
      (rest : Utf8Prefix src next stop) : Utf8Prefix src pos stop

theorem Utf8Prefix.validate {src : Source} {pos stop : Nat} (h : Utf8Prefix src pos stop) :
    validateUtf8 src pos = validateUtf8 src stop := by
  induction h with
  | empty => rfl
  | cons first _ ih => rw [validateUtf8_step, first]; exact ih

theorem validateUtf8_terminal (src : Source) (pos : Nat) :
    match validateUtf8 src pos with
    | none => Utf8Prefix src pos src.length
    | some d => Utf8Prefix src pos d.offset ∧ sourceCharacter src d.offset = .error d := by
  rw [validateUtf8_step]
  cases h : sourceCharacter src pos with
  | eof =>
    have he := sourceCharacter_eof.mp h
    subst pos
    exact .empty _
  | error d =>
    have hd : d.offset = pos := by
      unfold sourceCharacter at h
      split at h
      · cases h; rfl
      split at h
      · contradiction
      split at h <;> cases h
      rfl
    simp only [hd]
    exact ⟨.empty _, h⟩
  | scalar value next =>
    have hp := sourceCharacter_progress h
    have ih := validateUtf8_terminal src next
    cases hv : validateUtf8 src next <;> simp only [hv] at ih ⊢
    · exact .cons h ih
    · exact ⟨.cons h ih.1, ih.2⟩
termination_by src.length - pos
decreasing_by scalar_tac

theorem validateUtf8_ok {src : Source} {pos : Nat} :
    validateUtf8 src pos = none ↔ Utf8Prefix src pos src.length := by
  constructor
  · intro h
    have ht := validateUtf8_terminal src pos
    rw [h] at ht
    exact ht
  · intro h
    rw [h.validate, validateUtf8_step, sourceCharacter_eof.mpr rfl]

theorem validateUtf8_error {src : Source} {pos : Nat} {d : Diagnostic} :
    validateUtf8 src pos = some d ↔
      Utf8Prefix src pos d.offset ∧ sourceCharacter src d.offset = .error d := by
  constructor
  · intro h
    have ht := validateUtf8_terminal src pos
    rw [h] at ht
    exact ht
  · rintro ⟨hp, hd⟩
    rw [hp.validate, validateUtf8_step, hd]

end Spec.TypeScript
