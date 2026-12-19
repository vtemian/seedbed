import Proofs.TypeScript.Parser.Types
import Proofs.TypeScript.Parser.ParameterEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private theorem annotation_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    annotation_body src s pos depth ⦃ r out =>
      Post false (fun p => p.span.stop.val)
        (fun t p v => v.span = specSpan p.span ∧ Means (specSource src) t.arena p.id v) s r out
        (annotationReply (specSource src) ⟨specMode s.mode⟩ depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold annotation_body annotationReply
  apply Post.bind (Parser.parser_take_spec s src pos .Normal .Colon h .annotation call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro colon t _ _ ht hv _ _ _
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply WP.spec_mono (parse_type_spec src t colon.stop depth hv h32)
  rintro ⟨r, out⟩ hp
  cases r with
  | Ok _ => exact hp
  | Err e =>
    cases e
    case Miss =>
      obtain ⟨hm, vo, ha, hl, _, he⟩ := hp
      exact ⟨hm, vo, ha, hl, by simp, he⟩
    all_goals exact hp

theorem parse_annotation_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_annotation src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .annotation ⟨specMode s.mode⟩ pos.val) ⦄ := by
  unfold parse_annotation
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_annotation]
    step with annotation_body_spec src s pos d h h32 as ⟨r, t, hp⟩
    have hm := hp.mark .annotation "colon" pos.val
    cases r with
    | Ok p =>
      simp
      exact hm.close (by simp)
    | Err e =>
      cases e
      case Miss =>
        simp
        step with hm.rollback h as ⟨log, hl⟩
        exact hl
      all_goals
        simp
        exact hm.close (by simp)

theorem optional_annotation_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (hp : pos.val ≤ (specSource src).length) (h32 : U32.max < Usize.max) :
    optional_annotation src s pos depth ⦃ r out =>
      Post true (fun p => p.1.val) (fun t p v =>
        pos.val ≤ p.1.val ∧ p.1.val ≤ (specSource src).length ∧
        p.2.mapM (resolve (decode (specSource src) t.arena.nodes.val)) = some v) s r out
        (optReply pos.val (run grammar (specSource src) depth.val .annotation ⟨specMode s.mode⟩ pos.val)) ⦄ := by
  unfold optional_annotation
  step with parse_annotation_spec src s pos depth h h32 as ⟨r, out, hs⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hs
  cases r with
  | Ok p =>
    obtain ⟨v, tr, he, ⟨_, hn⟩, ht⟩ := hr
    have hb := (run_safe grammar (specSource src) depth.val .annotation ⟨specMode s.mode⟩
      pos.val hp v _ tr he).bounds
    simp only [WP.spec_ok, he]
    exact ⟨hm, hv, ha, hl, some v, tr, rfl, ⟨hb.1, hb.2, by unfold Means at hn; simp [hn]⟩, ht⟩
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
