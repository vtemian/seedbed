import Proofs.TypeScript.Parser.DriverTypeMemberWrap
import Proofs.TypeScript.Parser.DriverChain
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_member

open Spec.TypeScript

def Phase.target : Phase → rule.NodeRule
  | .Accessor => .AccessorSignature
  | .Index => .IndexSignature
  | .Named => .NamedSignature

def Phase.label : Phase → String
  | .Accessor => "accessor"
  | .Index => "index"
  | .Named => "named"

def Phase.weight : Phase → Nat
  | .Accessor => 2
  | .Index => 1
  | .Named => 0

def Phase.answer (p : Plan) : Phase → Initial.Reply Full.Node
  | .Accessor => Full.memberAccessor p.ctx p.read p.q.pos.val
  | .Index => Full.memberIndex p.ctx p.read p.q.pos.val
  | .Named => Full.memberNamed p.ctx p.read p.q.pos.val

def Phase.rest (p : Plan) : Phase → Initial.Reply Full.Node
  | .Accessor => Phase.answer p .Index
  | .Index => Phase.answer p .Named
  | .Named => .fail .miss

abbrev Phase.child (phase : Phase) (p : Plan) :=
  nodeRun p.source p.q.depth.val phase.target p.ctx p.q.pos.val

theorem Phase.bare {phase : Phase} {p : Plan} {v : Full.Node} {q : Nat} {tr : Initial.Derivation}
    (hit : phase.child p = .hit v q tr) :
    Full.bareMember v = true ∧ v.flags = Full.Flags.ofContext p.ctx := by
  cases phase with
  | Accessor =>
    exact Full.accessor_signature_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Index =>
    exact Full.index_signature_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Named =>
    exact Full.named_signature_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit

theorem Phase.step (phase : Phase) (p : Plan) :
    phase.answer p = Initial.choiceReply
      (Initial.markReply .type_member phase.label p.q.pos.val (phase.child p)) (phase.rest p) := by
  cases phase
  · rfl
  · rfl
  · change Phase.answer p .Named = Initial.choiceReply (Phase.answer p .Named) (.fail .miss)
    cases Phase.answer p .Named with
    | hit => rfl
    | fail why => cases why <;> rfl

private theorem request_eq (phase : Phase) (p : Plan) :
    request p.q p.front phase =
      ok (.Call (.Node phase.target) p.q (.Signatures (.MemberBody p.q p.front phase))) := by
  cases phase <;> rfl

private theorem request_spec (p : Plan) (phase : Phase) (fuel : Nat)
    (bound : phase.weight < fuel) {t : full.Parser} (h : p.Ready t) :
    request p.q p.front phase ⦃ k => p.send (phase.answer p) k t ⦄ := by
  induction fuel generalizing t phase with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := p.mode.trans (congrArg specMode h.ext.1.symm)
    rw [request_eq, WP.spec_ok, phase.step]
    apply Delivers.call (Nat.lt_succ_self _)
      (p.children.node phase.target (by cases phase <;> rfl) mode p.context h.ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue p.source) t r u (phase.child p) at post
    obtain ⟨more, reply⟩ := post
    have grow := h.ext.trans more
    simp only [resume, resume_signature, after_body]
    cases r with
    | Ok x =>
      obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, span, means⟩, seen⟩ := reply
      have advance : p.q.pos.val ≤ p.source.length → p.q.pos.val < item.span.stop.val :=
        fun valid => (nodeProgress phase.target (by cases phase <;> rfl) valid hit).1
      rw [hit]
      exact p.wrap_spec grow (h.front.grow more.2.2.1) ⟨rfl, span, means⟩
        (Phase.bare hit) advance
        { tr with marks := ⟨.type_member, phase.label, p.q.pos.val, item.span.stop.val⟩ :: tr.marks }
        (by simp [seen, h.tokens, Initial.Derivation.append])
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
          | Accessor =>
            apply WP.spec_bind (recur .Index (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Index =>
            apply WP.spec_bind (recur .Named (Nat.lt_of_lt_of_le (by decide) size) ready)
            intro k done
            rw [WP.spec_ok]
            exact done
          | Named =>
            simp only [h.front.1]
            apply WP.spec_bind (trace.Trace.rollback p.valid grow.2.1 grow.2.2.2)
            rintro log ⟨valid, _, tokens⟩
            erw [failed, Std.bind_ok, WP.spec_ok]
            apply Delivers.done
            exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
        all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl

theorem Plan.body_spec (p : Plan) {t : full.Parser} (h : p.Ready t) :
    request p.q p.front .Accessor ⦃ k =>
      p.send (Full.memberAccessor p.ctx p.read p.q.pos.val) k t ⦄ :=
  request_spec p .Accessor 3 (by decide) h

end seedbed_typescript.parser.driver.type_member
