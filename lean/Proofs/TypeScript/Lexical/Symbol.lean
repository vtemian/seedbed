import Proofs.TypeScript.Lexical.Literal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

theorem punctuation_spec (b : U8) (hs : b.val ≠ 47) (he : b.val ≠ 61)
    (hg : b.val ≠ 62) (hl : b.val ≠ 60) :
    punctuation b ⦃ r => r.map specTokenKind = Initial.punctuation b.val ⦄ := by
  unfold punctuation
  split <;> simp only [WP.spec_ok] <;> try rfl
  simp only [u8_eq_iff] at *
  unfold Initial.punctuation
  split <;> first | rfl | contradiction

private theorem next_of_match {src : Source} {pos stop byte : Nat}
    (h : matchBytes src pos [byte] = some stop) : stop = pos + 1 :=
  (matchBytes_bounds h).1

@[step]
theorem symbol_spec (src : Slice U8) (pos : Usize) (first : source.ByteStep)
    (goal : token.Goal) (mode : token.Mode) :
    symbol src pos first goal mode ⦃ r =>
      specLex specLexeme r = Initial.symbol (specSource src) pos.val (specByteStep first)
        (specGoal goal) (specMode mode) ⦄ := by
  unfold symbol Initial.symbol
  simp [u8_eq_iff, specByteStep]
  split
  next hs =>
    cases goal <;> simp [hs, specGoal, specLex, specLexeme, specTokenKind, Initial.punctuation]
    exact simple_regex_spec src pos first.next
  next hs =>
    split
    next he =>
      step as ⟨suffix, hf⟩
      cases suffix with
      | none => simp [he, ← hf, specLex, specLexeme, specTokenKind, Initial.punctuation]
      | some stop =>
        have hw : stop.val = first.next.val + 1 := next_of_match hf.symm
        simp [he, ← hf, specLex, specLexeme, specTokenKind, hw]
    next he =>
      split
      next hg =>
        cases goal <;> simp [hg, specGoal, specLex, specLexeme, specTokenKind, Initial.punctuation]
        step as ⟨suffix, hf⟩
        cases suffix with
        | none => simp [← hf]
        | some stop =>
          have hw : stop.val = first.next.val + 1 := next_of_match hf.symm
          simp [← hf, hw]
      next hg =>
        split
        next hl =>
          cases mode <;> simp [hl, specMode, specLex, specLexeme, specTokenKind, Initial.punctuation]
          step as ⟨suffix, hf⟩
          cases suffix with
          | none => simp [← hf]
          | some stop =>
            have hw : stop.val = first.next.val + 1 := next_of_match hf.symm
            step as ⟨star, hstar⟩
            rw [← hw, ← hstar, ← hf]
            cases star <;> simp
        next hl =>
          step with punctuation_spec first.value hs he hg hl as ⟨kind, hk⟩
          cases kind <;> simp [hs, he, hg, hl, ← hk, specLex, specLexError, specLexeme]

end seedbed_typescript.scanner
