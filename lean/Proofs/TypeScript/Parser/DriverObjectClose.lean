import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverPrefix
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.ObjectBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_binding

open Spec.TypeScript
open list (Head child)

theorem property_eq (head : Head) :
    property head = ok (.Call (.Node .BindingProperty) (child head) (.Bindings (.ObjectBinding head))) := rfl

theorem close_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (h : t.log.Valid) (h32 : U32.max < Usize.max)
    (lo : head.start.val ≤ head.items.span.stop.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    close src t head ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (NodeValue (specSource src)) t r out
        (Full.objectBindingFinish (specSource src) ctx head.start.val v) ⦄ := by
  have stop : v.span.stop = head.items.span.stop.val := congrArg Span.stop rel.span
  unfold close Full.objectBindingFinish
  apply WP.spec_bind (scanner.scan_correct src head.items.span.stop .Normal t.mode)
  intro item hi
  simp only [specGoal] at hi
  rw [hm, stop, ← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, .refl h, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .RightBrace = .rightBrace by rfl]
    by_cases hr : specTokenKind right.kind = .rightBrace
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, .refl h, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec t.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, .refl h, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := t) hv ht
    have bounds := (Initial.scan_valid (t := specToken right) hi.symm).1.1.bounds
    let u := { t with log }
    let node : full.Node :=
      ⟨⟨head.start, right.span.stop⟩, head.context, .ObjectBindingPattern head.items⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .objectBindingPattern (.many v .nil)
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length := ⟨Nat.le_trans lo bounds.1, bounds.2⟩
      rw [full.decodeNode, ite_eq_left span]
      simp only [node, hc, rel.2]
      rfl
    apply WP.spec_mono (driver.publish_spec (s := u) hv h32 hd rfl)
    rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, nodeRel⟩)⟩
    · exact ⟨_, rfl, ext.trans more, Or.inl size⟩
    · refine ⟨_, rfl, ext.trans more, _, _, _, rfl, ⟨p, rfl, nodeRel⟩, ?_⟩
      simp [same, u, ht]

private theorem finish_settled {src : Source} {ctx : Initial.Context} {start : Nat}
    {items : Initial.Items Full.Node} (r : Rule) :
    Full.objectBindingFinish src ctx start items ≠ .fail (.pending r) := by
  unfold Full.objectBindingFinish
  split
  · simp
  split <;> simp

theorem close_delivers {src : Slice U8} {s t : full.Parser} {head : Head}
    {ctx : Initial.Context} {items : Initial.Items Full.Node} {first : Initial.Derivation}
    {depth : Nat} (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    close src t head ⦃ next u => Delivers src depth (nodePost src s (Initial.prependReply first
      (Full.objectBindingFinish (specSource src) ctx head.start.val items))) next u ⦄ := by
  apply WP.spec_mono (close_spec src t head ctx hm hc ext.2.1 h32
    (valid.lo.trans valid.rel.bounds.1) valid.rel)
  rintro ⟨step, out⟩ ⟨r, rfl, result⟩
  apply Delivers.done
  exact dispatch.StagePost.prepend ext ht Full.objectBindingFinish_committed finish_settled result

end seedbed_typescript.parser.driver.object_binding
