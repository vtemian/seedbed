import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ModuleBlockRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_block

open Spec.TypeScript

abbrev Goal (src : Slice U8) (s : full.Parser) (head : Head) (a : Initial.Reply Full.Node) :=
  Delivers src (head.q.depth.val + 1) (nodePost src s a)

private theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ids : full.Items) (items : Initial.Items Full.Node) (ctx : Initial.Context)
    (stop : Usize) (first : Initial.Derivation)
    (hc : head.q.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (rel : full.ItemsRel (specSource src) t ids items ids.span.stop.val)
    (lo : head.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length) :
    finish t head ids stop ⦃ next u => Goal src s head
      (Initial.prependReply first (.hit (Full.moduleBlockNode ctx head.start.val stop.val items)
        stop.val {})) next u ⦄ := by
  rw [finish]
  let node : full.Node := ⟨⟨head.start, stop⟩, head.q.context, .ModuleBlock ids⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.moduleBlockNode ctx head.start.val stop.val items) := by
    rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
    simp only [node, hc, rel.2]
    rfl
  apply WP.spec_mono (publish_spec ext.2.1 h32 hd (full.decodeNode_span hd))
  rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨ext.trans more, _, _, first.append {}, rfl, ⟨item, rfl, result⟩,
    by simp [log, ht, Initial.Derivation.append]⟩

theorem close_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ids : full.Items) (items : Initial.Items Full.Node) (ctx : Initial.Context)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (rel : full.ItemsRel (specSource src) t ids items ids.span.stop.val)
    (lo : head.start.val ≤ ids.span.stop.val) :
    after_list src t head (.Ok (.Items ids)) ⦃ next u => Goal src s head
      (Initial.prependReply first (Full.moduleBlockClose (specSource src) ctx head.start.val
        items ids.span.stop.val)) next u ⦄ := by
  rw [after_list, Full.moduleBlockClose]
  apply WP.spec_bind (import_token.take_spec src t ids.span.stop .RightBrace .Required ctx
    hm ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .RightBrace = .rightBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨ext.trans more, post⟩
    all_goals
      refine ⟨ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨right, _, tr, hit, ⟨hs, rfl, _, low, high⟩, seen⟩ := post
    have rightEnd : right.span.stop = span.stop.val := congrArg Span.stop hs
    rw [hit, Full.import_bind_hit, Full.prependReply_append, rightEnd]
    exact finish_spec src s u head ids items ctx span.stop (first.append tr)
      hc h32 (ext.trans more)
      (by simp [seen, ht, Initial.Derivation.append]) (rel.grow more.2.2.1) (lo.trans low) high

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
        (Full.moduleBlockClose (specSource src) ctx head.start.val)))
      (.Call (.Items .StatementList) head.q (.Modules (.Block head))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t head.q (.Items .StatementList) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src)
      head.q.depth.val .statement_list ctx head.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  simp only [driver.resume, resume_module]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_list, saved]
      exact pending_spec h grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_list, failed, Std.bind_ok] <;> erw [WP.spec_ok]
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
        (q.depth.val + 1) .module_block ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_module_block _ rfl, Full.moduleBlockReply]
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
    erw [hit, Full.import_bind_hit, opening, WP.spec_ok]
    apply Delivers.tagged
    exact child_spec src s t ⟨s.log.live, {q with pos := span.stop}, span.start⟩
      ctx tr mode hc h h32 ih rfl ext seen lo

end seedbed_typescript.parser.driver.module_block
