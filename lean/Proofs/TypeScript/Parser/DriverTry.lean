import Proofs.TypeScript.Parser.DriverControlStart
import Spec.TypeScript.Full.TryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.handlers

open Spec.TypeScript
open control

variable {src : Slice U8} {s t u : full.Parser} {lead : control.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

variable {id : full.NodeId} {bodyNode : Full.Node} {c f : Option full.NodeId}
  {caught lastNode : Option Full.Node}

private theorem emit_spec (h : Ready src s t lead ctx first)
    (block : full.Means (specSource src) t id bodyNode) (x : Opt src t c caught)
    (y : Opt src t f lastNode) :
    emit t lead (.TryStatement id c f) ⦃ next u => control.Goal src s lead first
      (.hit (Full.tryNode ctx lead.start.val bodyNode caught lastNode lead.q.pos.val)
        lead.q.pos.val {}) next u ⦄ := by
  apply h.emit_spec
  unfold full.Means at block
  rw [full.decodeNode, ite_eq_left ⟨h.lo, h.hi⟩]
  simp only [h.context, block, x, y, Full.tryNode]
  rfl

private theorem after_catch_spec (h : Ready src s t lead ctx first)
    (block : full.Means (specSource src) t id bodyNode) (x : Opt src t c caught) :
    after_catch src t lead id c ⦃ next => control.Goal src s lead first
      (Full.tryAfterCatch (specSource src) ctx (read src lead)
        lead.start.val bodyNode caught lead.q.pos.val) next t ⦄ := by
  have someEq : core.option.Option.is_some c = caught.isSome := by
    cases c <;> cases caught <;> try rfl
    all_goals simp [Opt, full.resolveOptional] at x
  simp only [after_catch, Std.bind_ok, Full.tryAfterCatch, someEq]
  apply h.gate_spec (.Handler caught.isSome) (ask lead .FinallyClause (.TryFinal id c))
    (Full.tryFinal ctx (read src lead) lead.start.val bodyNode caught)
  rw [ask_eq, WP.spec_ok, Full.tryFinal, Full.control_opt]
  apply h.ask_spec .FinallyClause (.TryFinal id c) rfl
    (.hit (Full.tryNode ctx lead.start.val bodyNode caught none lead.q.pos.val) lead.q.pos.val {})
    (fun v q => .hit (Full.tryNode ctx lead.start.val bodyNode caught (some v) q) q {})
  · intro u more ready
    rw [absent]
    exact emit_spec ready (block.grow more.2.2.1) (arrow.optional_grow x more.2.2.1) rfl
  intro u item v tr more ready rel _ _
  rw [accept]
  exact emit_spec ready (block.grow more.2.2.1) (arrow.optional_grow x more.2.2.1)
    (some_opt rel.2.2)

private theorem catch_spec (h : Ready src s t lead ctx first)
    (block : full.Means (specSource src) t id bodyNode) :
    control.Goal src s lead first (Full.tryCatch (specSource src) ctx (read src lead)
      lead.start.val bodyNode lead.q.pos.val) (askStep lead .CatchClause (.TryCatch id)) t := by
  rw [Full.tryCatch, Full.control_opt]
  apply h.ask_spec .CatchClause (.TryCatch id) rfl
    (Full.tryAfterCatch (specSource src) ctx (read src lead)
      lead.start.val bodyNode none lead.q.pos.val)
    (fun v q => Full.tryAfterCatch (specSource src) ctx (read src lead)
      lead.start.val bodyNode (some v) q)
  · intro u more ready
    rw [absent]
    apply WP.spec_bind (after_catch_spec ready (block.grow more.2.2.1)
      (c := none) (caught := none) rfl)
    intro k go
    rw [WP.spec_ok]
    exact go
  intro u item v tr more ready rel _ _
  rw [accept]
  apply WP.spec_bind (after_catch_spec ready (block.grow more.2.2.1) (some_opt rel.2.2))
  intro k go
  rw [WP.spec_ok]
  exact go

theorem try_spec (h : Ready src s t lead ctx first) :
    body src t lead .TryBody ⦃ next => control.Goal src s lead first
      (Full.tryBody (specSource src) ctx (read src lead) lead.start.val lead.q.pos.val)
        next t ⦄ := by
  rw [body, Full.tryBody, Full.controlBlock, Initial.bindReply_assoc]
  apply h.gate_spec .Brace (ask lead .Block .TryBody)
    (fun p => Initial.bindReply (Initial.cutReply p (read src lead .block ctx p))
      (Full.tryCatch (specSource src) ctx (read src lead) lead.start.val))
  rw [ask_eq, WP.spec_ok, Full.control_cut]
  apply h.ask_spec .Block .TryBody rfl (.fail (.syntaxError lead.q.pos.val))
    (Full.tryCatch (specSource src) ctx (read src lead) lead.start.val)
  · intro u _ ready
    simp only [absent, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ready.ext, rfl⟩
  intro u item v tr _ ready rel _ _
  simp only [accept, ask_eq, Std.bind_ok, WP.spec_ok]
  exact catch_spec ready rel.2.2

theorem last_spec (h : Ready src s t lead ctx first) :
    last src t lead ⦃ next => control.Goal src s lead first
      (Full.controlBlock (specSource src) ctx (read src lead) lead.q.pos.val) next t ⦄ := by
  rw [last, Full.controlBlock]
  apply h.gate_spec .Brace (ok (.Call (.Node .Block) lead.q (.Cut lead.saved lead.q.pos)))
    (fun p => Initial.cutReply p (read src lead .block ctx p))
  rw [WP.spec_ok, h.saved]
  exact Delivers.cut first h.log h.ext h.tokens
    (h.children t lead.q (.Node .Block) ctx rfl h.mode h.context h.ext.2.1)

end seedbed_typescript.parser.driver.handlers
