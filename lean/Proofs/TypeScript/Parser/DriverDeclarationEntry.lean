import Proofs.TypeScript.Parser.DriverDeclarationGroup
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration

open Spec.TypeScript

private theorem keep_local (state : full.Parser) (q : full.Request) (s : full.Parser)
    (r : Reply) (ne : r ≠ .Err (.Parse .Miss)) :
    finish state ⟨q, ⟨s.log.live, none, q.pos⟩, ⟨none, false, false⟩⟩ r = ok (.Done r, state) := by
  cases r with
  | Ok => rfl
  | Err err =>
    cases err with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (ne rfl)

private theorem local_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    worker src s ⟨q, ⟨s.log.live, none, q.pos⟩, ⟨none, false, false⟩⟩
      ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
        (Full.localDeclarationReply src.spec ctx q.pos.val q.depth.val Full.driverRules))
          next u ⦄ := by
  let head : Head := ⟨q, ⟨s.log.live, none, q.pos⟩, ⟨none, false, false⟩⟩
  apply worker_spec (head := head) hm hc h ih
  intro r t answer
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, same, absent⟩ := answer
    rw [Full.localDeclarationReply]
    simp only [work, read, head, Style.spec] at absent
    rw [absent, Initial.choiceReply]
    simp only [head, finish]
    apply WP.spec_mono (grouped_spec src t q ctx false
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32 ih)
    rintro ⟨next, u⟩ result
    exact result.mono fun _ _ reply => dispatch.StagePost.retry ext same reply
  · rw [keep_local _ _ _ _ miss, WP.spec_ok]
    exact Delivers.done (dispatch.StagePost.keep answer miss _)

private theorem keep_export (src : reader.Input) (state : full.Parser) (q : full.Request)
    (r : Reply) (ne : r ≠ .Err (.Parse .Miss)) : after_export src state q r = ok (.Done r, state) := by
  cases r with
  | Ok => simp only [after_export, Std.bind_ok]; rfl
  | Err err =>
    cases err with
    | Pending => simp only [after_export, Std.bind_ok]; erw [Std.bind_ok]; rfl
    | Parse e =>
      cases e <;> first | contradiction | (simp only [after_export, Std.bind_ok]; erw [Std.bind_ok]; rfl)

theorem after_export_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    let first := Full.Read.run (Full.incremental Full.driverRules) src.spec
      q.depth.val .exported_declaration ctx q.pos.val
    Delivers src (q.depth.val + 1) (nodePost src s (Initial.choiceReply first
      (Full.localDeclarationReply src.spec ctx q.pos.val q.depth.val Full.driverRules)))
      (.Call (.Node .ExportedDeclaration) q (.Statements (.AfterExport q))) s := by
  intro first
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .ExportedDeclaration) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (NodeValue src.spec) s r t first at answer
  rw [driver.resume, resume_statement]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, same, absent⟩ := answer
    simp only [after_export, trace.Trace.checkpoint, Std.bind_ok, absent, Initial.choiceReply]
    erw [Std.bind_ok]
    apply WP.spec_mono (local_spec src t q ctx
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32 ih)
    rintro ⟨next, u⟩ result
    exact result.mono fun _ _ reply => dispatch.StagePost.retry ext same reply
  · rw [keep_export _ _ _ _ miss, WP.spec_ok]
    exact Delivers.done (answer.keep miss _)

theorem exported_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let k ← grouped s q true; ok (k, s)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .exported_declaration ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_exported_declaration _ rfl]
  exact grouped_spec src s q ctx true hm hc h h32 ih

end seedbed_typescript.parser.driver.declaration
