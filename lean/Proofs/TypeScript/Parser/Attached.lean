import Proofs.TypeScript.Parser.Look
import Proofs.TypeScript.Parser.TypeEval
import Proofs.TypeScript.Parser.TypeStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

theorem attachedReply_ne_miss (src : Source) (ctx : Context) (depth pos : Nat) :
    attachedReply src ctx depth pos ≠ .fail .miss := by
  unfold attachedReply
  dsimp only
  cases bindReply _ _ with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply]

theorem attached_arguments_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (hp : pos.val ≤ (specSource src).length) (ih : ArgumentsSpec src depth) :
    attached_arguments src s pos depth ⦃ r out =>
      Post true (fun p => p.1.val) (fun t p v =>
        pos.val ≤ p.1.val ∧ p.1.val ≤ (specSource src).length ∧
        p.2.mapM (decodeItems (specSource src) (decode (specSource src) t.arena.nodes.val)) =
          some (v.map Initial.Delimited.items)) s r out
        (attachedReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  unfold attached_arguments attachedReply
  step with look_same_line_spec src pos s.mode ⟨.TypeDelimiter, .Less⟩ .type
    (run grammar (specSource src) depth.val) as ⟨found, hf⟩
  simp only [specGoal, specTokenKind] at hf
  cases found with
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, h, by simp, by simp, none, {}, rfl, ⟨Nat.le_refl _, hp, rfl⟩, by simp⟩
  | true =>
    simp only [hf, ↓reduceIte, bindReply_pure]
    step with ih s pos h as ⟨r, out, hs⟩
    obtain ⟨hm, hv, ha, hl, hr⟩ := hs
    cases r with
    | Ok args =>
      obtain ⟨v, tr, he, ⟨_, hd⟩, ht⟩ := hr
      have hb := (run_safe grammar (specSource src) depth.val .type_arguments (.root (specMode s.mode))
        pos.val hp v _ tr he).bounds
      simp only [WP.spec_ok, he]
      exact ⟨hm, hv, ha, hl, some v, tr, rfl, ⟨hb.1, hb.2, by simp [hd]⟩, ht⟩
    | Err e =>
      cases e <;> simp only [WP.spec_ok]
      case Miss =>
        obtain ⟨ht, he⟩ := hr
        rw [he]
        exact ⟨hm, hv, ha, hl, none, {}, rfl, ⟨Nat.le_refl _, hp, rfl⟩, by simp [ht rfl]⟩
      case TooLarge => exact ⟨hm, hv, ha, hl, hr⟩
      all_goals
        rw [hr]
        exact ⟨hm, hv, ha, hl, rfl⟩

end seedbed_typescript.parser.types
