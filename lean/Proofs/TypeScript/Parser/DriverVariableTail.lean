import Proofs.TypeScript.Parser.DriverVariableField
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.variable

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {id : Full.Node} {bang ty : Option Full.Node} {first : Initial.Derivation}

private def output (head : Head) (init : Option full.NodeId) : full.Node :=
  ⟨⟨head.binding.span.start, head.q.pos⟩, head.q.context,
    .VariableDeclaration head.binding.id head.bang head.ty init⟩

private theorem Ready.emit (h : Ready src s t head ctx id bang ty first)
    {i : Option full.NodeId} {v : Option Full.Node} (hi : Opt src t i v) :
    advance t head .Initializer i ⦃ k u =>
      Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
        (.hit (Full.variableValue ctx id bang ty v head.q.pos.val) head.q.pos.val {}))) k u ⦄ := by
  let node := output head i
  let value := Full.variableValue ctx id bang ty v head.q.pos.val
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length := ⟨h.lo, h.hi⟩
  have span : value.span = specSpan node.span := by
    simp only [value, Full.variableValue, Full.Node.inContext, Full.Node.span, h.binding.2.1]
    rfl
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    have ident := h.binding.2.2
    unfold full.Means at ident
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, output, h.context, ident, h.marker, h.annotation, hi, value,
      Full.variableValue, h.binding.2.1]
    rfl
  rw [advance]
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width decode span)
  rintro ⟨k, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  apply Delivers.done
  exact ⟨h.ext.trans more, value, head.q.pos.val, first.append {}, rfl,
    ⟨p, rfl, rel⟩, by simp [same, h.tokens, Initial.Derivation.append]⟩

theorem Ready.init_spec (h : Ready src s t head ctx id bang ty first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Full.variableInit (read src head) ctx id bang ty head.q.pos.val)))
      (request head .Initializer) t := by
  apply h.field_spec .Initializer
    (fun init stop => .hit (Full.variableValue ctx id bang ty init stop) stop {})
  intro u stop i v trace ready resolved
  exact ready.emit resolved

theorem Ready.type_spec (h : Ready src s t head ctx id bang none first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Full.variableType (read src head) ctx id bang head.q.pos.val)))
      (request head .Annotation) t := by
  apply h.field_spec .Annotation (Full.variableInit (read src head) ctx id bang)
  intro u stop i v trace ready resolved
  let updated := { moved head stop with ty := i }
  have typed : Ready src s u updated ctx id bang v trace :=
    ⟨ready.mode, ready.context, ready.log, ready.width, ready.children, ready.saved, ready.ext,
      ready.binding, ready.marker, resolved, ready.lo, ready.hi, ready.tokens⟩
  simp only [advance, field_eq, Std.bind_ok, WP.spec_ok]
  exact typed.init_spec

theorem Ready.bang_spec (h : Ready src s t head ctx id none none first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Initial.bindReply (Initial.optReply head.q.pos.val
        (read src head .definite_assignment ctx head.q.pos.val))
        (Full.variableType (read src head) ctx id)))) (request head .Bang) t := by
  apply h.field_spec .Bang (Full.variableType (read src head) ctx id)
  intro u stop i v trace ready resolved
  let updated := { moved head stop with bang := i }
  have marked : Ready src s u updated ctx id v none trace :=
    ⟨ready.mode, ready.context, ready.log, ready.width, ready.children, ready.saved, ready.ext,
      ready.binding, resolved, ready.annotation, ready.lo, ready.hi, ready.tokens⟩
  simp only [advance, field_eq, Std.bind_ok, WP.spec_ok]
  exact marked.type_spec

end seedbed_typescript.parser.driver.variable
