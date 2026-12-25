import Proofs.TypeScript.Parser.DriverHeritageLook
import Proofs.TypeScript.Parser.DriverHeritageSuffix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage

open Spec.TypeScript

theorem element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    element src s q ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .heritage_element ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_heritage_element _ rfl, Full.heritageElementReply]
  rw [element]
  apply WP.spec_bind (heritage_look.ahead_spec src s.mode q ctx hm hc)
  rintro r ⟨eq, errCase⟩
  rw [← eq]
  cases r with
  | Err err =>
    obtain ⟨e, rfl⟩ := errCase err rfl
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok b =>
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | true =>
      simp only [heritage_look.Answer, Initial.bindReply_pure, trace.Trace.checkpoint,
        ↓reduceIte, Std.bind_ok, WP.spec_ok]
      refine Delivers.tagged _ _ _ ?_
      apply Delivers.call (Nat.lt_succ_self _)
        (ih s q (.Node .LeftHandSide) ctx rfl hm hc h)
      intro reply t post
      change dispatch.StagePost (NodeValue src.spec) s reply t
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .left_hand_side ctx q.pos.val) at post
      obtain ⟨ext, answer⟩ := post
      simp only [driver.resume, resume_type, resume]
      cases reply with
      | Err err =>
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
        cases err with
        | Pending => exact ⟨answer.1, by rw [answer.2]; rfl⟩
        | Parse e =>
          cases e
          case Miss => exact ⟨answer.1, by rw [answer.2]; rfl⟩
          case TooLarge => exact answer
          all_goals rw [answer]; rfl
      | Ok x =>
        obtain ⟨node, p, tr, hit, ⟨left, rfl, rel⟩, seen⟩ := answer
        rw [hit, rel.1, Full.import_bind_hit]
        exact suffix_spec h h32 ext (hm.trans (congrArg specMode ext.1.symm)) hc ih
          ⟨rfl, rel.2⟩ seen

end seedbed_typescript.parser.driver.heritage
