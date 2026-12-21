import Proofs.TypeScript.Parser.Head
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.head

open Spec.TypeScript Spec.TypeScript.Initial

private theorem arrow_types_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    arrow_types src s pos depth ⦃ r out => DelimitedPost (specSource src) false s r out
      (eval (specSource src) (run grammar (specSource src) depth.val)
        (.root (specMode s.mode)) pos.val Initial.arrowTypes) ⦄ := by
  unfold arrow_types Initial.arrowTypes
  rw [eval, eval_ref]
  step with types.parse_type_parameters_spec src s pos depth h h32 as ⟨r, out, hp⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hp
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨hm, hv, ha, hl, ?_⟩
    cases e
    case Miss => exact ⟨by simp, by rw [hr.2]⟩
    case TooLarge => exact hr
    all_goals rw [hr]
  | Ok d =>
    obtain ⟨v, tr, he, hd, ht⟩ := hr
    rw [he]
    have hc := hd.trailing
    rcases out with ⟨mode, log, arena⟩
    change mode = s.mode at hm
    rw [← hm]
    cases mode <;> cases hb : d.items.trailing_comma <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, specMode, hc, hb]
    all_goals first
      | exact ⟨hm, hv, ha, hl, v, tr, rfl, hd, ht⟩
      | exact ⟨hm, hv, ha, hl, by simp, rfl⟩

private theorem arrow_head_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    arrow_head_body src s pos depth ⦃ r out =>
      Post false (fun p => p.arrow.stop.val) (ArrowRel (specSource src)) s r out
        (eval (specSource src) (run grammar (specSource src) depth.val) (.root (specMode s.mode)) pos.val
          (Initial.arrowTypes ⋄ .ref .parameter_list ⋄ tok .arrow)) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold arrow_head_body
  simp only [eval_seq, eval_ref, bindReply_assoc, bindReply_pure]
  apply Post.bind (arrow_types_spec src s pos depth h h32)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro ts t _ _ ht vt _ _ hts
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (types.parse_parameter_list_spec src t ts.span.stop depth vt h32)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro params u _ _ hu vu ha _ hp
  simp [← hu]
  apply Post.bind (Parser.parser_take_spec u src params.span.stop .Normal .Arrow vu .arrow_function call)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro arrow v _ _ _ vv hb _ ⟨hs, _, _⟩
  simp
  exact ⟨rfl, vv, by simp, by simp, _, {}, rfl, ⟨hts.grow (ha.trans hb), hp.grow hb, hs⟩, by simp⟩

theorem arrow_head_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    arrow_head src s pos depth ⦃ r out =>
      Post true (fun p => p.arrow.stop.val) (ArrowRel (specSource src)) s r out
        (eval (specSource src) (run grammar (specSource src) depth.val)
          (.root (specMode s.mode)) pos.val Initial.arrowHead) ⦄ := by
  unfold arrow_head Initial.arrowHead
  rw [eval_attempt]
  step as ⟨saved, hs⟩
  subst saved
  step with arrow_head_body_spec src s pos depth h h32 as ⟨r, t, hp⟩
  exact Parser.parser_attempt_spec hp h

end seedbed_typescript.parser.head
