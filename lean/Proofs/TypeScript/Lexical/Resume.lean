import Proofs.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

open Spec.TypeScript

deriving instance DecidableEq for token.TokenKind

theorem specTokenKind_injective : Function.Injective specTokenKind := by
  have inv : Function.LeftInverse (fun k : TokenKind => token.TokenKind.ofNat k.ctorIdx)
      specTokenKind := by
    intro k
    have he : (specTokenKind k).ctorIdx = k.ctorIdx := by cases k <;> rfl
    exact (congrArg token.TokenKind.ofNat he).trans (token.TokenKind.ofNat_ctorIdx k)
  exact inv.injective

theorem specToken_injective : Function.Injective specToken := by
  have span : Function.Injective specSpan := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp [specSpan, UScalar.eq_equiv]
  have kind : Function.Injective specTriviaKind := by
    intro a b
    cases a <;> cases b <;> simp [specTriviaKind]
  have trivia : Function.Injective specTrivia := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp [specTrivia, kind.eq_iff, span.eq_iff]
  have goal : Function.Injective specGoal := by
    intro a b
    cases a <;> cases b <;> simp [specGoal]
  have flags : Function.Injective specFlags := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp [specFlags]
  rintro ⟨_, _, u, _, _⟩ ⟨_, _, v, _, _⟩
  simp only [specToken, Token.mk.injEq, specTokenKind_injective.eq_iff, span.eq_iff,
    (List.map_injective_iff.mpr trivia).eq_iff, goal.eq_iff, flags.eq_iff]
  rintro ⟨rfl, rfl, h, rfl, rfl⟩
  rw [alloc.vec.Vec.ext u v h]

theorem scanner.scan_jsx_resume (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    scan src pos .JsxChild mode ⦃ r => ∀ t, r = .Ok t →
      t.span.start = pos ∧ t.leading.val = [] ⦄ := by
  apply WP.spec_mono (scan_correct src pos .JsxChild mode)
  rintro _ hr t rfl
  have ht : Initial.scan (specSource src) pos.val .jsxChild (specMode mode) =
      .ok (specToken t) := hr.symm
  obtain ⟨hs, hl⟩ := Initial.scan_jsx_child ht
  exact ⟨UScalar.eq_of_val_eq hs, List.map_eq_nil_iff.mp hl⟩

end seedbed_typescript
