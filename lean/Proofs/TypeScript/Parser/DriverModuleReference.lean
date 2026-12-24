import Proofs.TypeScript.Parser.DriverModulePath
import Proofs.TypeScript.Parser.DriverCursorRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_path

open Spec.TypeScript

private theorem fallback_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) {s' : full.Parser}
    (ext : full.Extends s' s) (same : s.log.tokens = s'.log.tokens) :
    resume src s q (.Err (.Parse .Miss)) ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s'
        (Full.modulePathReply (specSource src) ctx q.pos.val q.depth.val)) next u ⦄ := by
  rw [resume]
  apply WP.spec_bind (path_spec src s q ctx hm hc h h32)
  rintro ⟨r, u⟩ result
  obtain ⟨more, post⟩ := full.Post.retry ext same result
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨more, post⟩
  | Ok pair =>
    obtain ⟨p, cursor⟩ := pair
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨lo, gap, bound⟩ := Full.modulePath_bounds hit
    rw [rel.2.2.1] at lo gap
    rw [rel.1] at gap bound
    have read : driver.cursor.Read.Valid (specSource src) q.pos.val u ⟨p, cursor⟩ v cursor.val :=
      ⟨rfl, rel.2, lo, gap, bound⟩
    apply WP.spec_bind read.done_spec
    rintro next ⟨x, rfl, rel'⟩
    rw [WP.spec_ok]
    rw [rel.1] at hit
    exact Delivers.done ⟨more, _, _, tr, hit, rel', tokens⟩

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start q ⦃ k => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .module_reference ctx q.pos.val)) k s ⦄ := by
  rw [Full.run_incremental_module_reference _ rfl, start, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.node (q := q) .ExternalModuleReference rfl hm hc h)
  intro r t result
  rw [driver.resume, resume_module]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    change dispatch.StagePost (dispatch.NodeValue (specSource src)) s (.Err (.Parse .Miss)) t
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .external_module_reference ctx q.pos.val) at result
    obtain ⟨ext, post⟩ := result
    rw [post.2, Initial.markReply, Initial.choiceReply]
    exact fallback_spec src t q ctx (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32
      ext post.1
  have kept := ((dispatch.StagePost.tagged result .module_reference "external" q.pos.val).keep
    miss (Full.modulePathReply (specSource src) ctx q.pos.val q.depth.val)).cursor q.pos.val
  have same : resume src t q r = ok (.Done r, t) := by
    cases r with
    | Ok => rfl
    | Err e =>
      cases e with
      | Pending => rfl
      | Parse err => cases err <;> first | rfl | exact False.elim (miss rfl)
  rw [same, WP.spec_ok]
  exact Delivers.done kept

end seedbed_typescript.parser.driver.module_path
