import Proofs.TypeScript.Parser.Take
import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

theorem trailing_comma_spec (src : Slice U8) (s : Parser) (pos : Usize)
    (h : s.log.Valid) (hp : pos.val ≤ (specSource src).length) (owner : Rule) (call : Call Value) :
    trailing_comma src s pos ⦃ r out =>
      Post true (fun p => p.1.val) (fun _ p v => p.2 = v.isSome ∧
        pos.val ≤ p.1.val ∧ p.1.val ≤ (specSource src).length) s r out
        (optReply pos.val (eval (owner := owner) (specSource src) call (.root (specMode s.mode)) pos.val
          (.tok .normal .comma))) ⦄ := by
  unfold trailing_comma
  step with Parser.parser_take_spec s src pos .Normal .Comma h owner call as ⟨r, out, hs⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hs
  simp only [specGoal, specTokenKind] at hr
  cases r with
  | Ok span =>
    obtain ⟨v, tr, he, ⟨_, lo, hi⟩, ht⟩ := hr
    simp only [WP.spec_ok, he]
    exact ⟨hm, hv, ha, hl, some v, tr, rfl, ⟨rfl, lo.le, hi⟩, ht⟩
  | Err e =>
    cases e <;> simp only [WP.spec_ok]
    case Miss =>
      obtain ⟨ht, he⟩ := hr
      rw [he]
      exact ⟨hm, hv, ha, hl, none, {}, rfl, ⟨rfl, Nat.le_refl _, hp⟩, by simp [ht trivial]⟩
    case TooLarge => exact ⟨hm, hv, ha, hl, hr⟩
    all_goals
      rw [hr]
      exact ⟨hm, hv, ha, hl, rfl⟩

end seedbed_typescript.parser.types
