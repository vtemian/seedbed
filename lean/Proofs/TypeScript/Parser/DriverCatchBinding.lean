import Proofs.TypeScript.Parser.DriverCatchClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.handlers

open Spec.TypeScript
open control

variable {src : Slice U8} {s t u : full.Parser} {lead : control.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

variable {id : full.Parsed} {«name» : Full.Node}

private theorem init_spec (h : Ready src s t lead ctx first)
    (binding : full.NodeRel (specSource src) t id «name» id.span.stop.val)
    (le : id.span.start.val ≤ lead.q.pos.val)
    {i : Option full.NodeId} {ty : Option Full.Node} (x : Opt src t i ty) :
    control.Goal src s lead first (Initial.bindReply
      (Full.variableInit (read src lead) ctx «name» none ty lead.q.pos.val)
      (Full.catchClose (specSource src) ctx (read src lead) lead.start.val))
      (askStep lead .Initializer (.CatchInit id i)) t := by
  rw [Full.variableInit, Initial.bindReply_assoc, Full.control_opt]
  simp only [Initial.bindReply_pure]
  let finish := Full.catchClose (specSource src) ctx (read src lead) lead.start.val
  apply h.ask_spec .Initializer (.CatchInit id i) rfl
    (finish (Full.variableValue ctx «name» none ty none lead.q.pos.val) lead.q.pos.val)
    (fun v q => finish (Full.variableValue ctx «name» none ty (some v) q) q)
  · intro u more ready
    rw [absent]
    exact declaration_spec ready (binding.grow more) le (arrow.optional_grow x more.2.2.1) rfl
  intro u item v tr more ready rel low _
  rw [accept]
  exact declaration_spec ready (binding.grow more) (le.trans low)
    (arrow.optional_grow x more.2.2.1) (some_opt rel.2.2)

private theorem type_spec (h : Ready src s t lead ctx first)
    (binding : full.NodeRel (specSource src) t id «name» id.span.stop.val)
    (le : id.span.start.val ≤ lead.q.pos.val) :
    control.Goal src s lead first (Initial.bindReply
      (Full.variableType (read src lead) ctx «name» none lead.q.pos.val)
      (Full.catchClose (specSource src) ctx (read src lead) lead.start.val))
      (askStep lead .Annotation (.CatchType id)) t := by
  rw [Full.variableType, Initial.bindReply_assoc, Full.control_opt]
  let finish := Full.catchClose (specSource src) ctx (read src lead) lead.start.val
  apply h.ask_spec .Annotation (.CatchType id) rfl
    (Initial.bindReply (Full.variableInit (read src lead) ctx «name» none none lead.q.pos.val) finish)
    (fun v q => Initial.bindReply (Full.variableInit (read src lead) ctx «name» none (some v) q) finish)
  · intro u more ready
    simp only [absent, ask_eq, Std.bind_ok, WP.spec_ok]
    exact init_spec ready (binding.grow more) le rfl
  intro u item v tr more ready rel low _
  simp only [accept, ask_eq, Std.bind_ok, WP.spec_ok]
  exact init_spec ready (binding.grow more) (le.trans low) (some_opt rel.2.2)

private theorem need_spec (h : Ready src s t lead ctx first) :
    control.Goal src s lead first
      (Full.catchNeed (specSource src) ctx (read src lead) lead.start.val lead.q.pos.val)
      (askStep lead .BindingName .CatchName) t := by
  rw [Full.catchNeed, Full.catchDecl, Initial.bindReply_assoc, Full.control_recover]
  apply h.ask_spec .BindingName .CatchName rfl
    (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val)
    (fun «name» p => Initial.bindReply (Full.variableType (read src lead) ctx «name» none p)
      (Full.catchClose (specSource src) ctx (read src lead) lead.start.val))
  · intro u _ ready
    rw [absent]
    exact ready.missing_spec
  intro u item v tr _ ready rel _ stop
  have limits := rel.2.2.bounds
  have le : item.node.span.start.val ≤ item.stop.val := by
    rw [← stop rfl]
    rw [rel.2.1] at limits ⊢
    exact limits.1
  simp only [accept, ask_eq, Std.bind_ok, WP.spec_ok]
  exact type_spec ready rel le

theorem binding_spec (h : Ready src s t lead ctx first) :
    binding src t lead ⦃ next u => control.Goal src s lead first
      (Full.catchAfter (specSource src) ctx (read src lead) lead.start.val lead.q.pos.val)
      next u ⦄ := by
  rw [binding, Full.catchAfter]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .LeftParen .Token ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftParen = .leftParen by rfl] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2, Initial.optReply, Initial.bindReply_pure]
      apply WP.spec_bind (catch_body_spec (h.extend more post.1) (i := none) (v := none) rfl)
      intro k go
      rw [WP.spec_ok]
      exact go
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans more, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [control.Goal, hit, Initial.optReply, Full.import_bind_hit,
      Full.prependReply_append, advance_eq, ask_eq, Std.bind_ok]
    erw [WP.spec_ok]
    exact need_spec ready

end seedbed_typescript.parser.driver.handlers
