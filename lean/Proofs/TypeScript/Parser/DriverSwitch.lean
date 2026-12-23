import Proofs.TypeScript.Parser.DriverClause
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.switch

open Spec.TypeScript
open control

variable {src : Slice U8} {s t u : full.Parser} {lead : control.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

variable {id : full.NodeId} {test : Full.Node}

private theorem body_spec (h : Ready src s t lead ctx first)
    (testRel : full.Means (specSource src) t id test) :
    body src t lead id ⦃ next => control.Goal src s lead first
      (Full.switchBody (specSource src) ctx (read src lead)
        lead.start.val test lead.q.pos.val) next t ⦄ := by
  rw [body, Full.switchBody]
  apply h.gate_spec .Brace (ask lead .CaseBlock (.SwitchBody id))
    (fun p => Initial.bindReply (read src lead .case_block ctx p)
      (fun v q => .hit (Full.switchNode ctx lead.start.val test v) q {}))
  rw [ask_eq, WP.spec_ok, Full.control_bind]
  apply h.ask_spec .CaseBlock (.SwitchBody id) rfl (.fail .miss)
    (fun v q => .hit (Full.switchNode ctx lead.start.val test v) q {})
  · intro u _ ready
    rw [absent]
    exact ready.decline_spec
  intro u item v tr more ready rel _ stop
  have test' := testRel.grow more.2.2.1
  have child := rel.2.2
  unfold full.Means at test' child
  rw [accept]
  apply ready.emit_spec
  rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
  simp only [ready.context, test', child, Full.switchNode, stop rfl]
  rfl

private theorem close_spec (h : Ready src s t lead ctx first)
    (testRel : full.Means (specSource src) t id test) :
    close src t lead id ⦃ next u => control.Goal src s lead first
      (Full.switchClose (specSource src) ctx (read src lead)
        lead.start.val test lead.q.pos.val) next u ⦄ := by
  simp only [close, advance_eq, Std.bind_ok, Full.switchClose]
  apply h.required .RightParen
    (fun u p => do let k ← body src u (lead.moved p) id; ok (k, u))
    (Full.switchBody (specSource src) ctx (read src lead) lead.start.val test)
  intro u stop tr more ready
  apply WP.spec_bind (body_spec ready (testRel.grow more.2.2.1))
  intro k go
  rw [WP.spec_ok]
  exact go

private theorem test_spec (h : Ready src s t lead ctx first) :
    control.Goal src s lead first (Full.switchTest (specSource src) ctx
      (read src lead) lead.start.val lead.q.pos.val)
      (askStep lead .Expression .SwitchTest) t := by
  rw [Full.switchTest, Full.statementRead, Full.control_recover]
  apply h.ask_spec .Expression .SwitchTest rfl
    (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val)
    (Full.switchClose (specSource src) ctx (read src lead) lead.start.val)
  · intro u _ ready
    rw [absent]
    exact ready.missing_spec
  intro u item v tr _ ready rel _ _
  rw [accept]
  exact close_spec ready rel.2.2

theorem opening_spec (h : Ready src s t lead ctx first) :
    opening src t lead ⦃ next u => control.Goal src s lead first
      (Full.switchOpen (specSource src) ctx (read src lead) lead.start.val lead.q.pos.val)
        next u ⦄ := by
  simp only [opening, advance_eq, ask_eq, Std.bind_ok, Full.switchOpen]
  apply h.required .LeftParen
    (fun u p => ok (askStep (lead.moved p) .Expression .SwitchTest, u))
    (Full.switchTest (specSource src) ctx (read src lead) lead.start.val)
  intro u stop tr _ ready
  rw [WP.spec_ok]
  exact test_spec ready

end seedbed_typescript.parser.driver.switch
