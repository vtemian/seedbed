import Proofs.TypeScript.Parser.DriverBlockClose
import Proofs.TypeScript.Parser.DriverPending
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.block

open Spec.TypeScript

private theorem child_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src head.q.depth.val) (saved : head.saved = s.log.live)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (lo : head.start.val ≤ head.q.pos.val) :
    Goal src s head (Initial.prependReply first
      (Initial.bindReply (Initial.cutReply head.q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          head.q.depth.val .statement_list ctx head.q.pos.val))
        (Full.blockClose (specSource src) ctx head.start.val head.multi)))
      (.Call (.Items .StatementList) head.q (.Statements (.Block head))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t head.q (.Items .StatementList) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src)
      head.q.depth.val .statement_list ctx head.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  simp only [driver.resume, resume_statement]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_list, saved]
      exact pending_spec h grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_list, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨items, stop, tr, hit, ⟨ids, rfl, rel⟩, seen⟩ := result
    obtain ⟨rfl, resolved⟩ := rel
    rw [hit, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec src s u head ids items ctx (first.append tr)
      (hm.trans (congrArg specMode more.1.symm)) hc h32 grow
      (by simp [seen, ht, Initial.Derivation.append]) ⟨rfl, resolved⟩
      (lo.trans (Initial.run_hit_le hit))

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .block ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_block _ rfl, Full.blockReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .LeftBrace .Token ctx hm h trivial)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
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
    obtain ⟨left, _, tr, hit, ⟨hs, rfl, lo, _, _⟩, seen⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have opening : left.span.start = span.start.val := congrArg Span.start hs
    rw [hit, Full.import_bind_hit, opening, Full.blockPeek]
    apply WP.spec_bind (scanner.scan_correct src span.stop .Normal t.mode)
    intro item peek
    simp only [specGoal, ← mode] at peek
    rw [← peek]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok next =>
      simp only [specScan, Initial.bindReply_pure, yield_expression.preceding_line_break_eq,
        Std.bind_ok, WP.spec_ok]
      apply Delivers.tagged
      exact child_spec src s t ⟨s.log.live, {q with pos := span.stop}, span.start,
        (specToken next).precedingLineBreak⟩ ctx tr mode hc h h32 ih rfl ext seen lo

end seedbed_typescript.parser.driver.block
