import Proofs.TypeScript.Parser.DriverClassPhase
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_element

open Spec.TypeScript

private theorem request_spec (p : Plan) (phase : Phase) (fuel : Nat)
    (bound : phase.weight < fuel) {t : full.Parser} (h : p.Ready t) :
    request p.q p.front phase ⦃ k => p.send (phase.answer p) k t ⦄ := by
  induction fuel generalizing t phase with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := p.mode.trans (congrArg specMode h.ext.1.symm)
    have scope : (phase.scope p).mode = specMode t.mode := by cases phase <;> exact mode
    rw [request_eq, WP.spec_ok, phase.step]
    apply Delivers.call (Nat.lt_succ_self _)
      (p.children.node (q := phase.input p) phase.target (by cases phase <;> rfl)
        scope rfl h.ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue p.source) t r u (phase.child p) at post
    obtain ⟨more, reply⟩ := post
    have grow := h.ext.trans more
    simp only [resume, resume_class, after_body]
    cases r with
    | Ok x =>
      obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, span, means⟩, seen⟩ := reply
      have advance : p.q.pos.val ≤ item.span.stop.val := nodeRun_le hit
      simp only [hit, child_eq, Std.bind_ok]
      exact p.wrap_spec (phase.input p) (phase.scope p) rfl grow (h.front.grow more.2.2.1) ⟨rfl, span, means⟩
        (Phase.bare hit) (by cases phase <;> rfl) advance
        { tr with marks := ⟨.class_element, phase.label, p.q.pos.val, item.span.stop.val⟩ :: tr.marks }
        (by simp [seen, h.tokens])
    | Err e =>
      cases e with
      | Pending target =>
        simp only [h.front.1]
        exact pending_spec p.valid grow (by rw [reply.2]; rfl)
      | Parse problem =>
        cases problem
        case Miss =>
          rw [reply.2]
          have ready := h.move more reply.1
          have size := Nat.le_of_lt_succ bound
          cases phase with
          | Static =>
            apply WP.spec_bind (recur .Getter (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Getter =>
            apply WP.spec_bind (recur .Setter (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Setter =>
            apply WP.spec_bind (recur .Constructor (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Constructor =>
            apply WP.spec_bind (recur .Index (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Index =>
            apply WP.spec_bind (recur .Method (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Method =>
            simp only [last_eq, Std.bind_ok]
            have small : (Phase.next p).weight < Phase.Method.weight := by
              unfold Phase.next
              split <;> decide
            apply WP.spec_bind (recur (Phase.next p) (Nat.lt_of_lt_of_le small size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Accessor | Property =>
            simp only [h.front.1]
            apply WP.spec_bind (trace.Trace.rollback_entries p.valid grow.2.1 grow.2.2.2)
            rintro log ⟨valid, _, tokens⟩
            erw [failed, Std.bind_ok, WP.spec_ok]
            apply Delivers.done
            exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
        all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl

theorem Plan.body_spec (p : Plan) {t : full.Parser} (h : p.Ready t) :
    request p.q p.front .Static ⦃ k =>
      p.send (Full.classStaticCase p.ctx p.read p.q.pos.val) k t ⦄ :=
  request_spec p .Static 7 (by decide) h

end seedbed_typescript.parser.driver.class_element
