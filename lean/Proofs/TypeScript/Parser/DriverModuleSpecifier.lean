import Proofs.TypeScript.Parser.DriverModuleAttributes
import Proofs.TypeScript.Parser.DriverTypeCursor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_attributes

open Spec.TypeScript


theorem specifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    specifier src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .module_specifier ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_module_specifier _ rfl, Full.moduleSpecifierReply, specifier]
  apply WP.spec_bind (attribute_entry.text_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2, Initial.markReply, Initial.choiceReply]
      erw [WP.spec_ok]
      apply Delivers.mono (Delivers.forward (owner := .module_specifier) (label := "expression")
        (ih.cursorNode (q := q) .Expression rfl (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1))
      exact fun _ _ hp => dispatch.StagePost.retry ext post.1 hp
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok item =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    rw [hit]
    erw [WP.spec_ok]
    exact Delivers.done ⟨ext, v, _, _, rfl, Or.inl ⟨item, rfl, rel⟩, tokens⟩

end seedbed_typescript.parser.driver.module_attributes
