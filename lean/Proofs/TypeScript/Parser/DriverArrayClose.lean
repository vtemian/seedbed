import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.ArrayBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array_binding

open Spec.TypeScript
open list (Head)

theorem close_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (h : t.log.Valid) (h32 : U32.max < Usize.max)
    (lo : head.start.val ≤ head.items.span.stop.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    close src t head ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (NodeValue (specSource src)) t r out
        (Full.arrayBindingFinish (specSource src) ctx head.start.val v) ⦄ := by
  have stop : v.span.stop = head.items.span.stop.val := congrArg Span.stop rel.span
  unfold close Full.arrayBindingFinish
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
      show specTokenKind .RightBracket = .rightBracket by rfl]
    by_cases hr : specTokenKind right.kind = .rightBracket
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
      ⟨⟨head.start, right.span.stop⟩, head.context, .ArrayBindingPattern head.items⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .arrayBindingPattern (.many v .nil)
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

end seedbed_typescript.parser.driver.array_binding
