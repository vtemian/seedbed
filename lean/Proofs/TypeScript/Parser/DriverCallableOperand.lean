import Proofs.TypeScript.Parser.DriverCallableFinish
import Proofs.TypeScript.Parser.DriverAnnotation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {tail : Tail} {ctx : Initial.Context}
  {origin : Full.CallableOrigin} {types : Option Full.Delimited} {ps : Full.Delimited}
  {cursor : Nat} {first : Initial.Derivation} {pos : Usize}

private theorem Returning.predicate (h : Returning src s t tail ctx origin types ps cursor first pos)
    (anchor : Usize) :
    Delivers src (tail.head.lead.q.depth.val + 1) (cursorPost src tail.head.lead.q.pos.val s
      (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
        (Initial.cutReply anchor.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src)
            tail.head.lead.q.depth.val .type_or_predicate (ctx.enter .signatureReturn) pos.val))))
      (.Call (.Node .TypeOrPredicate)
        ⟨pos, tail.head.lead.q.depth, full.project (ctx.enter .signatureReturn)⟩
        (.Callable (.Result tail anchor))) t := by
  let child : full.Request := ⟨pos, tail.head.lead.q.depth, full.project (ctx.enter .signatureReturn)⟩
  have mode := (Initial.Context.enter_mode ctx .signatureReturn).trans h.mode
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t child (.Node .TypeOrPredicate) (ctx.enter .signatureReturn) rfl mode rfl h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) pos.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src)
      tail.head.lead.q.depth.val .type_or_predicate (ctx.enter .signatureReturn) pos.val) at post
  apply h.resume_spec anchor _ post
  intro v stop tr hit
  exact (Full.incremental_progress (r := .type_or_predicate) rfl h.hi hit).1

theorem Returning.probe_operand_spec (h : Returning src s t tail ctx origin types ps cursor first pos)
    (anchor : Usize) (probe : ctx.flags.typeProbe = true) :
    probe_operand src t tail pos anchor ⦃ next u =>
      Delivers src (tail.head.lead.q.depth.val + 1) (cursorPost src tail.head.lead.q.pos.val s
        (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
          (Initial.cutReply anchor.val (Full.callableProbeOperand (specSource src) ctx pos.val
            (Initial.run (Full.incremental Full.driverRules) (specSource src)
              tail.head.lead.q.depth.val))))) next u ⦄ := by
  rw [probe_operand, Full.callableProbeOperand_eq probe]
  apply WP.spec_bind (scanner.scan_correct src pos .TypeDelimiter t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, annotation.boundary_eq, Std.bind_ok, h.valid.context,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.typeOperandBoundary (specTokenKind x.kind) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact h.predicate anchor
    | true =>
      simp only [↓reduceIte]
      let child : full.Request :=
        ⟨pos, tail.head.lead.q.depth, full.project (ctx.enter .signatureReturn)⟩
      apply WP.spec_bind (annotation.missing_spec (specSource src) t child
        (ctx.enter .signatureReturn) rfl h.ext.2.1 h.width h.hi)
      rintro ⟨next, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
      · erw [WP.spec_ok]
        exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
      have stop : pos.val = p.span.stop.val := built.1
      have final := h.publish anchor p (Full.Node.missingType (ctx.enter .signatureReturn) pos.val)
        {} more ⟨rfl, built.2⟩ stop.le (by simp [same])
      rw [← stop] at final
      exact final

end seedbed_typescript.parser.driver.callable
