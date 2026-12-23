import Proofs.TypeScript.Parser.DriverControlStart
import Spec.TypeScript.Full.CatchRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.handlers

open Spec.TypeScript
open control

variable {src : Slice U8} {s t u : full.Parser} {lead : control.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

variable {id : full.NodeId} {decl : Full.Node}

theorem catch_body_spec (h : Ready src s t lead ctx first) {i : Option full.NodeId}
    {v : Option Full.Node} (x : Opt src t i v) :
    body src t lead (.CatchBody i) ⦃ next => control.Goal src s lead first
      (Full.catchBody (specSource src) ctx (read src lead)
        lead.start.val v lead.q.pos.val) next t ⦄ := by
  rw [body, Full.catchBody, Full.controlBlock, Initial.bindReply_assoc]
  refine h.gate_spec .Brace (ask lead .Block (.CatchBody i))
    (fun p => Initial.bindReply (Initial.cutReply p (read src lead .block ctx p))
      (fun child q => .hit (Full.catchNode ctx lead.start.val v child) q {})) ?_
  rw [ask_eq, WP.spec_ok, Full.control_cut]
  apply h.ask_spec .Block (.CatchBody i) rfl (.fail (.syntaxError lead.q.pos.val))
    (fun child q => .hit (Full.catchNode ctx lead.start.val v child) q {})
  · intro u _ ready
    simp only [absent, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ready.ext, rfl⟩
  intro u item child tr more ready rel _ stop
  have opt := arrow.optional_grow x more.2.2.1
  have block := rel.2.2
  unfold full.Means at block
  rw [accept]
  apply ready.emit_spec
  rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
  simp only [ready.context, opt, block, Full.catchNode, stop rfl]
  rfl

private theorem close_spec (h : Ready src s t lead ctx first)
    (x : full.Means (specSource src) t id decl) :
    close src t lead id ⦃ next u => control.Goal src s lead first
      (Full.catchClose (specSource src) ctx (read src lead)
        lead.start.val decl lead.q.pos.val) next u ⦄ := by
  simp only [close, advance_eq, Std.bind_ok, Full.catchClose]
  refine h.required .RightParen
    (fun u p => do let k ← body src u (lead.moved p) (.CatchBody (some id)); ok (k, u))
    (Full.catchBody (specSource src) ctx (read src lead) lead.start.val (some decl)) ?_
  intro u stop tr more ready
  apply WP.spec_bind (catch_body_spec ready (some_opt (x.grow more.2.2.1)))
  intro k go
  rw [WP.spec_ok]
  exact go

theorem declaration_spec (h : Ready src s t lead ctx first)
    {item : full.Parsed} {«name» : Full.Node} {ty init : Option Full.Node} {a b : Option full.NodeId}
    (binding : full.NodeRel (specSource src) t item «name» item.span.stop.val)
    (le : item.span.start.val ≤ lead.q.pos.val) (typeRel : Opt src t a ty)
    (initRel : Opt src t b init) :
    declaration src t lead item (a, b) ⦃ next u => control.Goal src s lead first
      (Full.catchClose (specSource src) ctx (read src lead) lead.start.val
        (Full.variableValue ctx «name» none ty init lead.q.pos.val) lead.q.pos.val) next u ⦄ := by
  let node : full.Node := ⟨⟨item.span.start, lead.q.pos⟩, lead.q.context,
    .VariableDeclaration item.id none a b⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.variableValue ctx «name» none ty init lead.q.pos.val) := by
    have nameRel := binding.2.2
    unfold full.Means at nameRel
    rw [full.decodeNode, ite_eq_left ⟨le, h.hi⟩]
    unfold Opt at typeRel initRel
    simp only [node, h.context, nameRel, typeRel, initRel, Full.variableValue, binding.2.1,
      show full.resolveOptional (full.decode (specSource src) t.nodes.val) none = some none by rfl]
    rfl
  rw [declaration]
  apply WP.spec_bind (push_spec h.ext.2.1 h.width hd (full.decodeNode_span hd))
  rintro ⟨r, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
  · simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  exact close_spec (h.extend more (by rw [same])) result.2.2

end seedbed_typescript.parser.driver.handlers
