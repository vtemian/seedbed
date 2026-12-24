import Proofs.TypeScript.Lexical.Token
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

private theorem kind_index (a : token.TokenKind) :
    a.read_discriminant.val = (specTokenKind a).ctorIdx := by
  cases a <;> simp [token.TokenKind.read_discriminant, specTokenKind] <;> rfl

theorem kind_eq (a b : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a b =
      ok (decide (specTokenKind a = specTokenKind b)) := by
  change ok (decide (a.read_discriminant = b.read_discriminant)) = _
  apply congrArg (fun x : Bool => ok x)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, decide_eq_true_iff, IScalar.eq_equiv, kind_index, kind_index, Int.ofNat_inj]
  have inv : Function.LeftInverse TokenKind.ofNat TokenKind.ctorIdx := TokenKind.ofNat_ctorIdx
  exact inv.injective.eq_iff

theorem kind_ne (a b : token.TokenKind) :
    core.cmp.PartialEq.ne.trait_default token.TokenKind.Insts.CoreCmpPartialEqTokenKind a b =
      ok (if specTokenKind a = specTokenKind b then false else true) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, kind_eq]
  by_cases hk : specTokenKind a = specTokenKind b <;> simp [hk]

end seedbed_typescript.parser
