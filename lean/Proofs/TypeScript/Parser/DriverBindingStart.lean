import Proofs.TypeScript.Parser.DriverBindingRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_element

open Spec.TypeScript

theorem elision_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (owner : Rule) (token : token.Token)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (valid : q.pos.val ≤ src.spec.bytes.length)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    elision s q token ⦃ next t => Delivers src (q.depth.val + 1) (result src q.pos.val s
      (.hit (Full.Node.inContext ctx ⟨q.pos.val, q.pos.val⟩ .omittedExpression .nil)
        token.span.stop.val ⟨[specToken token], [⟨owner, "elision", q.pos.val, token.span.stop.val⟩]⟩))
      next t ⦄ := by
  unfold elision
  step with trace.Trace.push_entries s.log token h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  let t := { s with log }
  let node : full.Node := ⟨⟨q.pos, q.pos⟩, q.context, .OmittedExpression⟩
  let omitted := Full.Node.inContext ctx ⟨q.pos.val, q.pos.val⟩ .omittedExpression .nil
  have ext := full.Extends.append_log (s := s) hv ht
  have hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      node = some omitted := by
    have span : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length := ⟨Nat.le_refl _, valid⟩
    rw [full.decodeNode, ite_eq_left span]
    simp only [node, hc]
    rfl
  apply WP.spec_bind (driver.push_spec (s := t) hv h32 hd rfl)
  rintro ⟨r, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · simp only [failed, Std.bind_ok]
    change ok (Step.Done (.Err (.Parse .TooLarge)), out) ⦃ next u => _ ⦄
    rw [WP.spec_ok]
    apply Delivers.done
    exact ⟨ext.trans more, Or.inl size⟩
  · change ok (Step.Done (.Ok (.At p token.span.stop)), out) ⦃ next u => _ ⦄
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext.trans more, _, _, _, rfl, ?_, ?_⟩
    · rw [dispatch.ElementValue, ite_eq_left (by rfl)]
      exact ⟨p, token.span.stop, rfl, rfl, rfl, rel.2⟩
    · simp [same, t, ht, quiet.1, quiet.2]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (result src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .binding_element ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_binding_element _ rfl, Full.bindingElementReply]
  unfold start
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok token =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .ok (specToken token) := hi.symm
    have bounds := (reader.scan_valid scan).1.1.bounds
    have valid := Nat.le_trans bounds.1 bounds.2
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken token).kind = specTokenKind token.kind by rfl,
      show specTokenKind .Comma = .comma by rfl]
    by_cases comma : specTokenKind token.kind = .comma
    case neg =>
      simp only [ite_eq_right comma, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
      exact call_rest src s q ctx hm hc h h32 ih valid
    simp only [ite_eq_left comma, Bool.false_eq_true, ↓reduceIte]
    exact elision_spec src s q ctx .binding_element token hc h h32 valid

end seedbed_typescript.parser.driver.binding_element
