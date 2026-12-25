import Proofs.TypeScript.Parser.DriverNamespaceBlock
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_space

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {lead : Token × Full.Node} {names : List Full.Node} {first : Initial.Derivation}

theorem Ready.tail_spec [src.Fresh] (h : Ready src s t head ctx lead names first)
    (fuel : Nat) (room : src.spec.bytes.length - head.pos.val < fuel) :
    next head ⦃ k => Goal src s head (Initial.prependReply first
      (Full.namespaceRest src.spec ctx head.pos.val (read src head)
        head.ns lead names fuel)) k t ⦄ := by
  induction fuel generalizing t head names first with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [next, WP.spec_ok, Full.namespaceRest_succ h.hi]
    dsimp only
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t {head.lead.q with pos := head.pos} (.Node .NamespaceSegment)
        ctx rfl h.mode h.context h.ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue src.spec) t r u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        head.lead.q.depth.val .namespace_segment ctx head.pos.val) at post
    obtain ⟨more, result⟩ := post
    have grow := h.ext.trans more
    rw [driver.resume, resume_module]
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [segment, h.start.saved]
        exact pending_spec h.log grow (by rw [result.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          rw [result.2, segment]
          apply WP.spec_bind (h.grow more result.1).block_spec
          intro k answer
          rw [WP.spec_ok]
          exact answer
        all_goals
          simp only [segment]
          erw [WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact result
        all_goals rw [result]; rfl
    | Ok value =>
      obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, sp, means⟩, seen⟩ := result
      obtain ⟨lt, hi⟩ := Full.Read.incremental_progress (r := .namespace_segment) rfl h.hi hit
      simp only [segment, hit, Full.prependReply_append]
      have capacity := h.size
      step with alloc.vec.Vec.push_spec head.names p (by scalar_tac) as ⟨xs, eq⟩
      have ready := h.add more (v := v) (item := p) ⟨rfl, sp, means⟩ lt hi
        (tr := tr) seen (xs := xs) eq
      change p.span.stop.val ≤ src.spec.bytes.length at hi
      change head.pos.val < p.span.stop.val at lt
      have smaller : src.spec.bytes.length - p.span.stop.val < fuel := by scalar_tac
      apply WP.spec_bind (ih ready smaller)
      intro k answer
      rw [WP.spec_ok]
      exact answer

end seedbed_typescript.parser.driver.named_space
