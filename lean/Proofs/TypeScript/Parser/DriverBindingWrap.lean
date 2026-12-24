import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.BindingEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_element

open Spec.TypeScript

def OptionalNode (src : Source) (s : full.Parser) (p : Option full.Parsed) (v : Option Full.Node) :
    Prop :=
  match p, v with
  | none, none => True
  | some item, some node => full.NodeRel src s item node item.span.stop.val
  | _, _ => False

variable {src : Source} {s t : full.Parser} {p : full.Parsed} {v : Full.Node} {next : Nat}
  {a : Option full.Parsed} {b : Option Full.Node}

theorem OptionalNode.none : OptionalNode src s none none := True.intro

theorem OptionalNode.some (h : full.NodeRel src s p v next) :
    OptionalNode src s (some p) (some v) :=
  ⟨rfl, h.2⟩

theorem OptionalNode.grow (h : OptionalNode src s a b) (ext : full.Extends s t) :
    OptionalNode src t a b := by
  cases a <;> cases b
  · exact h
  · exact h
  · exact h
  · exact full.NodeRel.grow h ext

theorem OptionalNode.getD (h : OptionalNode src s a b) (fallback : full.NodeRel src s p v next) :
    full.NodeRel src s (a.getD p) (b.getD v) (a.getD p).span.stop.val := by
  cases a <;> cases b
  · exact ⟨rfl, fallback.2⟩
  · exact False.elim h
  · exact False.elim h
  · exact h

theorem OptionalNode.resolve (h : OptionalNode src s a b) :
    full.resolveOptional (full.decode src s.nodes.val) (a.map full.Parsed.id) = Option.some b := by
  cases a <;> cases b
  · rfl
  · exact False.elim h
  · exact False.elim h
  · obtain ⟨_, _, means⟩ := h
    unfold full.Means at means
    rw [Option.map_some, full.resolveOptional, means]
    rfl

private def bindingNode (head : Head) (i : Option full.Parsed) : full.Node :=
  ⟨⟨(head.dots.getD (head.property.getD head.«name»)).span.start, (i.getD head.«name»).span.stop⟩,
    head.context, .BindingElement (head.dots.map full.Parsed.id)
      (head.property.map full.Parsed.id) head.«name».id
      (i.map full.Parsed.id)⟩

private theorem wrap_eq (state : full.Parser) (head : Head) (i : Option full.Parsed) :
    wrap state head i = publish state (bindingNode head i) := by
  rcases head with ⟨saved, context, dots, key, binding⟩
  cases dots <;> cases key <;> cases i <;> simp only [wrap, Std.bind_ok] <;> rfl

theorem wrap_spec {dots key init : Option Full.Node} {binding : Full.Node}
    (head : Head) (i : Option full.Parsed) (ctx : Initial.Context)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hc : head.context = full.project ctx)
    (hd : OptionalNode src s head.dots dots) (hk : OptionalNode src s head.property key)
    (hn : full.NodeRel src s head.«name» binding next)
    (hi : OptionalNode src s i init)
    (lo : (dots.getD (key.getD binding)).span.start ≤ (init.getD binding).span.stop) :
    wrap s head i ⦃ step out =>
      Published src s (Full.Node.binding ctx dots key binding init) (init.getD binding).span.stop
        step out ⦄ := by
  have first := hd.getD (hk.getD hn)
  have last := hi.getD hn
  have upper := last.2.2.bounds.2
  rw [first.2.1, last.2.1] at lo
  rw [last.2.1] at upper
  have bounds : (bindingNode head i).span.start.val ≤ (bindingNode head i).span.stop.val ∧
      (bindingNode head i).span.stop.val ≤ src.length := ⟨lo, upper⟩
  have span : (Full.Node.binding ctx dots key binding init).span = specSpan (bindingNode head i).span := by
    change (⟨(dots.getD (key.getD binding)).span.start, (init.getD binding).span.stop⟩ : Span) = _
    rw [first.2.1, last.2.1]
    rfl
  have means := hn.2.2
  unfold full.Means at means
  rw [wrap_eq, last.2.1]
  refine publish_spec h h32 ?_ span
  rw [full.decodeNode, ite_eq_left bounds, ← span]
  simp only [bindingNode, hc, hd.resolve, hk.resolve, means, hi.resolve]
  rfl

end seedbed_typescript.parser.driver.binding_element
