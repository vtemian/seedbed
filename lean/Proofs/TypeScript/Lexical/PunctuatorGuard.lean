import Proofs.TypeScript.Lexical.Literal
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Lexical.Punctuator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.punctuator

open Spec.TypeScript

@[step]
theorem permitted_spec (src : Slice U8) (stop : Usize) (mode : token.Mode) (kind : token.TokenKind) :
    permitted src stop mode kind ⦃ r =>
      r = punctuatorGuard (specSource src) stop.val (specMode mode) (specTokenKind kind) ⦄ := by
  unfold permitted punctuatorGuard
  simp [parser.kind_eq, show specTokenKind .QuestionDot = .questionDot from rfl,
    show specTokenKind .LessSlash = .lessSlash from rfl]
  split
  · step as ⟨byte, hb⟩
    cases byte with
    | none =>
      have he : (specSource src)[stop.val]? = none := by simpa [readByte] using hb.symm
      simp [he]
    | some first =>
      obtain ⟨b, hv, he⟩ := Option.map_eq_some_iff.mp hb.symm
      step as ⟨digit, hd⟩
      simp [hv, hd, specByteStep] at he ⊢
      simp [he.1]
  split
  next hl =>
    cases mode <;> simp [specMode, hl]
    step as ⟨star, hs⟩
    cases h : (specSource src)[stop.val]? <;> simp [matchBytes, readByte, h] at hs ⊢
    · simp [hs]
    split at hs <;> cases star <;> simp_all
  next hl => simp [hl]

end seedbed_typescript.scanner.punctuator
