import Proofs.TypeScript.Parser.DriverValueJumpOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jump_value

open Spec.TypeScript

private theorem begin_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (throwing : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    start src s q throwing ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.valueJumpReply src.spec ctx q.pos.val q.depth.val throwing
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val))) next t ⦄ := by
  let k : token.TokenKind := if throwing then .KwThrow else .KwReturn
  have hk : specTokenKind k = if throwing then .kwThrow else .kwReturn := by
    cases throwing <;> rfl
  have choose : (if throwing then ok token.TokenKind.KwThrow else ok token.TokenKind.KwReturn) =
      ok k := by cases throwing <;> rfl
  simp only [start, trace.Trace.checkpoint, choose, Std.bind_ok, Full.valueJumpReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos k (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, hk] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    rw [hit, Full.import_bind_hit, hs]
    apply WP.spec_bind (reader.scan_doc_spec src span.stop .Normal t.mode)
    intro item hi
    simp only [specGoal, ← mode] at hi
    rw [← hi]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok x =>
      let lead : Lead := ⟨{q with pos := span.stop}, span.start, s.log.live, throwing⟩
      have ready : Ready src s t lead ctx tr :=
        ⟨mode, hc, h, h32, ih, rfl, ext, seen, low, high⟩
      exact ready.route_spec x

theorem return_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    start src s q false ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .return_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_return_statement _ rfl, Full.markedJumpReply]
  apply WP.spec_mono (begin_spec src s q ctx false hm hc h h32 ih)
  rintro ⟨next, t⟩ result
  exact result.tagged _ _ _

theorem throw_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    start src s q true ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .throw_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_throw_statement _ rfl, Full.markedJumpReply]
  apply WP.spec_mono (begin_spec src s q ctx true hm hc h h32 ih)
  rintro ⟨next, t⟩ result
  exact result.tagged _ _ _

end seedbed_typescript.parser.driver.jump_value
