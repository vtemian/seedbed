import Proofs.TypeScript.Parser.DriverCommaTail
import Spec.TypeScript.Full.ParameterListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

private theorem next_past_end (src : reader.Input) [src.Fresh] (s : full.Parser) (head : Head)
    (depth : Nat) (h : s.log.Valid) (past : src.spec.bytes.length < head.items.span.stop.val) :
    comma.next src s.mode .Properties head ⦃ k => Delivers src depth
      (relatedPost (dispatch.ItemsValue src.spec) s
        (.fail (.lexical ⟨.invalidPosition, head.items.span.stop.val⟩))) k s ⦄ := by
  simp only [comma.next, Std.bind_ok, ↓reduceIte]
  apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop .Normal s.mode)
  intro item hs
  rw [reader.scan_past past] at hs
  cases item with
  | Ok _ => simp [specScan] at hs
  | Err e =>
    simp only [specScan, ScanResult.error.injEq] at hs
    simp only [failed, WP.spec_ok, ← hs]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩

private theorem empty_prefix {α : Type} (reply : Initial.Reply α) :
    Initial.prependReply {} reply = reply := by
  cases reply <;> rfl

theorem properties_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let step ← properties src s q; ok (step, s)) ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ItemsValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .property_list ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_property_list (extra := Full.driverRules) q.depth.val rfl]
  let head : Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  simp only [properties, trace.Trace.checkpoint, list.begin_eq, Std.bind_ok]
  by_cases valid : q.pos.val ≤ src.spec.bytes.length
  · have ready := Head.Valid.initial src.spec s s.log.live q.pos q.depth
      q.context q.pos (Nat.le_refl _) valid
    have tail := tail_spec src s s .Properties head ctx (Full.emptyArrayItems q.pos.val) {}
      q.depth.val (src.spec.bytes.length - q.pos.val + 1) h ih hm hc rfl rfl (.refl h) ready
      (by simp) (Nat.lt_succ_self _)
    rw [empty_prefix] at tail
    apply WP.spec_bind tail
    intro k started
    rw [WP.spec_ok]
    exact started.mono fun _ _ result => dispatch.StagePost.tagged result
      .property_list "list" q.pos.val
  · have past := Nat.lt_of_not_ge valid
    have bad : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .error ⟨.invalidPosition, q.pos.val⟩ := by
      rw [reader.scan_past past]
    simp only [Full.commaCollect, Full.commaItemsTail, Full.emptyArrayItems, Full.propertyRead,
      bad, Initial.bindReply, Initial.markReply]
    apply WP.spec_bind (next_past_end src s head (q.depth.val + 1) h past)
    intro k started
    rw [WP.spec_ok]
    exact started

private def openToken : Enclosure → token.TokenKind
  | .Arguments | .Parameters => .LeftParen
  | .TypeParameters => .Less

private theorem opening_eq (f : Enclosure) : opening f = ok (openToken f) := by
  cases f <;> rfl

private theorem openToken_eq (f : Enclosure) : specTokenKind (openToken f) = f.form.opening := by
  cases f <;> rfl

private theorem enclosed_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (p : Enclosure)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    enclosed src s q p ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.enclosedReply p.form src.spec ctx q.pos.val
          (nodeRun src.spec q.depth.val (Owner.Enclosed p).item ctx))) k t ⦄ := by
  unfold enclosed Full.enclosedReply
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok left =>
    have bounds := reader.scanned_bounds (x := left) hs.symm
    simp only [specScan, opening_eq, Std.bind_ok, kind_ne, openToken_eq,
      show (specToken left).kind = specTokenKind left.kind by rfl]
    by_cases hl : specTokenKind left.kind = p.form.opening
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint,
      list.begin_eq, Std.bind_ok]
    step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := s) hv ht
    let t := { s with log }
    let head : Head := ⟨s.log.live, left.span.start, q.depth, q.context,
      ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have valid := Head.Valid.initial src.spec t s.log.live left.span.start q.depth
      q.context left.span.stop bounds.1 bounds.2
    have tail := tail_spec src s t (.Enclosed p) head ctx (Full.emptyArrayItems left.span.stop.val)
      {tokens := [specToken left]} q.depth.val
      (src.spec.bytes.length - left.span.stop.val + 1) h ih hm hc rfl rfl ext valid
      (by simp [t, ht]) (Nat.lt_succ_self _)
    apply WP.spec_bind tail
    intro k started
    rw [WP.spec_ok]
    exact started.mono fun _ _ result => dispatch.StagePost.tagged result
      p.form.rule p.form.label q.pos.val (by cases p <;> decide)

theorem arguments_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    arguments src s q ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .arguments ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_arguments (extra := Full.driverRules) q.depth.val rfl]
  exact enclosed_spec src s q .Arguments ctx hm hc h ih

theorem parameters_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) (strict : ctx.flags.typeProbe = false) :
    parameters src s q ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .parameter_list ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_parameter_list_ordinary (extra := Full.driverRules) q.depth.val rfl strict]
  exact enclosed_spec src s q .Parameters ctx hm hc h ih

theorem type_parameters_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    type_parameters src s q ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .type_parameters ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_type_parameters (extra := Full.driverRules) q.depth.val rfl,
    reader.Input.typed_eq]
  cases js : src.javascript
  case some =>
    rw [show type_parameters src s q = ok (.Done missed, s) by
      simp [type_parameters, js, core.option.Option.is_some, failed, missed], WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  rw [show type_parameters src s q = enclosed src s q .TypeParameters by
    simp [type_parameters, js, core.option.Option.is_some], ite_eq_left (by rfl)]
  exact enclosed_spec src s q .TypeParameters ctx hm hc h ih

end seedbed_typescript.parser.driver.comma
