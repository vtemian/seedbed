import Proofs.TypeScript.Parser.DriverCursorCarry
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.ObjectPropertyRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

def SpreadForm.target : SpreadForm → Full.SpreadTarget
  | .Element => .element
  | .Property => .property

def SpreadForm.rule : SpreadForm → rule.NodeRule
  | .Element => .SpreadElement
  | .Property => .Property

private def spreadKind (f : SpreadForm) (id : full.NodeId) : full.Kind :=
  match f with
  | .Element => .SpreadElement id
  | .Property => .SpreadAssignment id

private theorem spread_kind_eq (f : SpreadForm) (id : full.NodeId) :
    spread_kind f id = ok (spreadKind f id) := by
  cases f <;> rfl

private theorem spread_span (f : SpreadForm) (ctx : Initial.Context) (span : Span) (v : Full.Node) :
    (f.target.build ctx span v).span = span := by
  cases f <;> rfl

private def fallback (f : SpreadForm) (src : Full.Read.Input) (d : Nat) (ctx : Initial.Context)
    (pos : Nat) : Initial.Reply Full.Node :=
  match f with
  | .Element => .fail .miss
  | .Property => Full.propertyFallback src ctx pos d Full.driverRules

private theorem run_spread (f : SpreadForm) (d : Nat) {src : Full.Read.Input} {ctx : Initial.Context}
    {pos : Nat} :
    nodeRun src (d + 1) f.rule ctx pos =
      Full.spreadReply f.target src ctx pos
        (Full.Read.run (Full.incremental Full.driverRules) src d .assignment_expression
          (ctx.enter .freshAssignment))
        (fallback f src d ctx pos) := by
  cases f with
  | Element =>
    exact Full.run_incremental_spread_element (extra := Full.driverRules) (ctx := ctx) d rfl
  | Property =>
    exact Full.run_incremental_property_complete (extra := Full.driverRules) (ctx := ctx) d rfl

abbrev PropertyFallback (src : reader.Input) (s : full.Parser) (q : full.Request) (ctx : Initial.Context) :=
  object_entry.fallback q ⦃ next => Delivers src (q.depth.val + 1)
    (cursorPost src q.pos.val s (Full.propertyFallback src.spec ctx q.pos.val
      q.depth.val Full.driverRules)) next s ⦄

private theorem fallback_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (f : SpreadForm) (ctx : Initial.Context) (h : s.log.Valid)
    (rest : PropertyFallback src s q ctx) :
    spread_fallback f q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (fallback f src.spec q.depth.val ctx q.pos.val)) next s ⦄ := by
  cases f with
  | Element =>
    simp only [spread_fallback, failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Property => exact rest

private theorem publish_spread (src : reader.Input) [src.Fresh] (s t : full.Parser) (f : SpreadForm)
    (ctx : Initial.Context)
    (pos depth : Nat) (dots : token.Token) (x : dispatch.Value) (item : cursor.Read) (v : Full.Node)
    (tr : Initial.Derivation) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (lo : dots.span.start.val ≤ item.node.span.stop.val)
    (unpack : cursor.unpack x = ok (some item))
    (valid : item.Valid src.spec pos t v item.stop.val)
    (tokens : trace.view t.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken dots) ++ tr.observed)) :
    after_spread t ⟨f, s.log.live, dots.span, full.project ctx⟩ (.Ok x) ⦃ next out =>
      Delivers src depth (cursorPost src pos s
        (f.target.finish ctx pos (specToken dots) (.hit v item.stop.val tr))) next out ⦄ := by
  have span := valid.node_rel.2.1
  have means := valid.node_rel.2.2
  let node : full.Node :=
    ⟨⟨dots.span.start, item.node.span.stop⟩, full.project ctx, spreadKind f item.node.id⟩
  let value := f.target.build ctx (specSpan node.span) v
  have hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length := ⟨lo, valid.gap.trans valid.bound⟩
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    dsimp only [node, value]
    cases f <;> simp only [spreadKind, means] <;> rfl
  simp only [after_spread, unpack, spread_kind_eq, Std.bind_ok, Full.SpreadTarget.finish, Initial.cutReply,
    span]
  apply WP.spec_mono (cursor.publish_spec (s := t) (stop := item.stop) ext.2.1 h32 hd
    (spread_span f ctx (specSpan node.span) v) valid.lo valid.gap valid.bound)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨result, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans grow, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans grow, _, _, _, rfl, rel, ?_⟩
    rw [same]
    cases f <;> simpa [SpreadForm.target, Full.SpreadTarget.rule] using tokens

private theorem call_operand (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (f : SpreadForm) (ctx : Initial.Context) (dots : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank dots])
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken dots)) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (f.target.finish ctx q.pos.val (specToken dots)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .assignment_expression (ctx.enter .freshAssignment) dots.span.stop.val)))
      (.Call (.Node .AssignmentExpression) (q.freshAt dots.span.stop)
        (.SpreadOperand ⟨f, s.log.live, dots.span, q.context⟩)) t := by
  have mode := hm.trans (congrArg specMode ext.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := q.freshAt dots.span.stop) (ctx := ctx.enter .freshAssignment)
      .AssignmentExpression rfl mode (q.freshAt_project dots.span.stop hc) ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec dots.span.stop.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .assignment_expression (ctx.enter .freshAssignment) dots.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_spread]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, after_spread, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := dots) hs
    have progress := Full.Read.incremental_progress (r := .assignment_expression) rfl bounds.2 hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, valid.end_eq, hc]
    exact publish_spread src s u f ctx q.pos.val (q.depth.val + 1) dots x item v tr h32 grow
      (bounds.1.trans valid.lo) unpack (valid.normalized.weaken (reader.scan_valid hs).1.1.bounds.1)
      (by simp [tokens, ht])

theorem spread_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (f : SpreadForm)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (rest : PropertyFallback src s q ctx) :
    spread src s q f ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (nodeRun src.spec (q.depth.val + 1) f.rule ctx q.pos.val)) next t ⦄ := by
  rw [run_spread f q.depth.val, Full.spreadReply]
  unfold spread
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok dots =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken dots).kind = specTokenKind dots.kind by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl,
      show (specToken dots).span.stop = dots.span.stop.val by rfl]
    by_cases hk : specTokenKind dots.kind = .ellipsis
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte]
      apply WP.spec_bind (fallback_spec src s q f ctx h rest)
      intro next result
      rw [WP.spec_ok]
      exact result
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log dots h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [full.Request.fresh_assignment_eq, Std.bind_ok, WP.spec_ok]
    exact call_operand src s { s with log } q f ctx dots hm hc h h32 ih
      (full.Extends.append_log hv ht) ht hi.symm

end seedbed_typescript.parser.driver.array
