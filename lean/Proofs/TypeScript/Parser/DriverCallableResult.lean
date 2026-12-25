import Proofs.TypeScript.Parser.DriverCallableOperand
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {tail : Tail} {ctx : Initial.Context}
  {origin : Full.CallableOrigin} {types : Option Full.Delimited} {ps : Full.Delimited}
  {cursor : Nat} {first : Initial.Derivation} {pos : Usize}

private theorem prepend {start : Nat} (marker : Initial.Derivation) (a : Initial.Reply Full.Node) :
    Full.callableFinish ctx start cursor origin types first ps (Initial.prependReply marker a) =
      Full.callableFinish ctx start cursor origin types (first.append marker) ps a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => simp [Full.callableFinish, Initial.prependReply, Initial.cutReply, Initial.Derivation.append]

private theorem Returning.push [src.Fresh] (h : Returning src s t tail ctx origin types ps cursor first pos)
    (x : token.Token) {log : trace.Trace} (hv : log.Valid)
    (ht : log.entries = t.log.entries ++ [trace.blank x])
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    Returning src s {t with log} tail ctx origin types ps cursor
      (first.append {tokens := [specToken x]}) x.span.stop := by
  have bounds := (reader.scan_valid (t := specToken x) hs).1.1.bounds
  exact ⟨h.mode, h.log, h.width, h.children, h.saved, h.ext.trans (full.Extends.append_log hv ht),
    h.valid.grow (List.prefix_refl _), h.anchor, h.lo.trans bounds.1, bounds.2, h.lower.trans bounds.1,
    by simp [ht, h.tokens]⟩

theorem result_spec [src.Fresh] (h : Returning src s t tail ctx origin types ps cursor first pos) :
    result src t tail pos ⦃ next u => Delivers src (tail.head.lead.q.depth.val + 1)
      (cursorPost src tail.head.lead.q.pos.val s (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
        (Full.callableResultReply src.spec ctx pos.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec
            tail.head.lead.q.depth.val)))) next u ⦄ := by
  have probe : tail.head.lead.q.context.type_probe = ctx.flags.typeProbe := by
    rw [h.valid.context]
    rfl
  rw [result, Full.callableResultReply]
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, probe, show (specToken x).kind = specTokenKind x.kind by rfl]
    cases hp : ctx.flags.typeProbe with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, kind_ne, Std.bind_ok,
        show specTokenKind .Arrow = .arrow by rfl]
      by_cases arrow : specTokenKind x.kind = .arrow
      · simp only [ite_eq_left arrow, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact h.signature
      · simp only [ite_eq_right arrow, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨h.ext, rfl⟩
    | true =>
      simp only [↓reduceIte, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show specTokenKind .Arrow = .arrow by rfl]
      by_cases arrow : specTokenKind x.kind = .arrow
      case neg =>
        simp only [ite_eq_right arrow, Full.callableProbeTarget,
          show (specToken x).kind = specTokenKind x.kind by rfl]
        exact h.probe_operand_spec pos hp
      rw [ite_eq_left arrow, Full.callableProbeTarget_arrow (t := specToken x) arrow, prepend]
      step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, pushed⟩
      rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
      exact (h.push x hv ht hs.symm).probe_operand_spec pos hp

end seedbed_typescript.parser.driver.callable
