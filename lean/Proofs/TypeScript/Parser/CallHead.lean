import Proofs.TypeScript.Parser.Head
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.head

open Spec.TypeScript Spec.TypeScript.Initial

theorem optional_arguments_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    optional_arguments src s pos depth ⦃ r out =>
      Post true (fun p => p.1.val) (fun t p v => OptionalItemsRel (specSource src) t p.2 v)
        s r out (optReply pos.val
          (run grammar (specSource src) depth.val .type_arguments (.root (specMode s.mode)) pos.val)) ⦄ := by
  unfold optional_arguments
  step with types.parse_type_arguments_spec src s pos depth h h32 as ⟨r, out, hs⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hs
  cases r with
  | Ok args =>
    obtain ⟨v, tr, he, ⟨_, hd⟩, ht⟩ := hr
    simp only [WP.spec_ok, he]
    exact ⟨hm, hv, ha, hl, some v, tr, rfl, by simp [OptionalItemsRel, hd], ht⟩
  | Err e =>
    cases e <;> simp only [WP.spec_ok]
    case Miss =>
      obtain ⟨ht, he⟩ := hr
      rw [he]
      exact ⟨hm, hv, ha, hl, none, {}, rfl, rfl, by simp [ht rfl]⟩
    case TooLarge => exact ⟨hm, hv, ha, hl, hr⟩
    all_goals
      rw [hr]
      exact ⟨hm, hv, ha, hl, rfl⟩

private theorem call_head_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    call_head_body src s pos depth ⦃ r out =>
      Post false (fun p => p.left.stop.val) (CallRel (specSource src)) s r out
        (eval (owner := .left_hand_side) (specSource src) (run grammar (specSource src) depth.val)
          (.root (specMode s.mode)) pos.val (opt (.ref .type_arguments) ⋄ tok .leftParen)) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold call_head_body
  rw [eval_seq, eval_opt, eval_ref]
  apply Post.bind (optional_arguments_spec src s pos depth h h32)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro ⟨stop, args⟩ t v _ ht vt _ _ hv
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (Parser.parser_take_spec t src stop .Normal .LeftParen vt .left_hand_side call)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left u x _ _ vu ha _ ⟨hl, _, _⟩
  simp
  exact ⟨rfl, vu, by simp, by simp, (v, x), {}, rfl, ⟨hv.grow (t := u) ha, hl⟩, by simp⟩

theorem call_head_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    call_head src s pos depth ⦃ r out =>
      Post true (fun p => p.left.stop.val) (CallRel (specSource src)) s r out
        (eval (specSource src) (run grammar (specSource src) depth.val)
          (.root (specMode s.mode)) pos.val Initial.callHead) ⦄ := by
  unfold call_head Initial.callHead
  rw [eval_attempt]
  step as ⟨saved, hs⟩
  subst saved
  step with call_head_body_spec src s pos depth h h32 as ⟨r, t, hp⟩
  exact Parser.parser_attempt_spec hp h

end seedbed_typescript.parser.head
