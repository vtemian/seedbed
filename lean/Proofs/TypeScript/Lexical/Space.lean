import Proofs.TypeScript.Lexical.Character
import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

theorem matchScalar_some_iff {codes : List Nat} {src : Source} {pos next : Nat} :
    matchScalar codes src pos = some next ↔
      ∃ value, sourceCharacter src pos = .scalar value next ∧ value ∈ codes := by
  cases h : sourceCharacter src pos with
  | scalar value stop => by_cases hm : value ∈ codes <;> simp [matchScalar, h, hm]
  | eof | error => simp [matchScalar, h]

theorem matchScalar_progress {codes : List Nat} {src : Source} {pos next : Nat}
    (h : matchScalar codes src pos = some next) : pos < next ∧ next ≤ src.length := by
  obtain ⟨_, hs, _⟩ := matchScalar_some_iff.mp h
  exact sourceCharacter_progress hs

theorem whiteSpace_progress {src : Source} {pos next : Nat}
    (h : whiteSpace src pos = some next) : pos < next ∧ next ≤ src.length :=
  matchScalar_progress h

theorem lineTerminator_progress {src : Source} {pos next : Nat}
    (h : lineTerminator src pos = some next) : pos < next ∧ next ≤ src.length :=
  matchScalar_progress h

theorem spaceRun_step (src : Source) (pos : Nat) :
    spaceRun src pos =
      match whiteSpace src pos with
      | some next => spaceRun src next
      | none => pos := by
  cases h : utf8Sequence src pos with
  | none =>
    have he := Lexical.characters_of_decode_none (src.drop pos) h
    have hw : whiteSpace src pos = none := by
      unfold whiteSpace matchScalar sourceCharacter
      rw [h]
      split_ifs <;> rfl
    simp [spaceRun, he, hw]
  | some pair =>
    obtain ⟨value, width⟩ := pair
    obtain ⟨hl, _, hb⟩ := utf8Sequence_bounds h
    have hp : pos < src.length := by scalar_tac
    have he := Lexical.characters_of_decode (src.drop pos) value width h
    by_cases hm : value ∈ whiteSpaceCodes <;>
      simp [spaceRun, whiteSpace, matchScalar, sourceCharacter, Nat.not_lt_of_ge hp.le, hp.ne, h,
        he, hm, List.drop_drop, Nat.add_assoc]

end Spec.TypeScript
