import Proofs.TypeScript.Parser.DriverParameterHead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript
open binding_element (OptionalNode)

private def beginAt (head : Head) : Usize :=
  if head.front.mods.isSome then head.front.first
  else (head.dots.getD head.«name»).span.start

private def node (head : Head) (ty init : Option full.Parsed) (stop : Usize) : full.Node :=
  ⟨⟨beginAt head, stop⟩, head.q.context, .Parameter head.front.mods
    (head.dots.map full.Parsed.id) head.«name».id (head.question.map full.Parsed.id)
    (ty.map full.Parsed.id) (init.map full.Parsed.id)⟩

private theorem child_eq (p : Option full.Parsed) : child p = ok (p.map full.Parsed.id) := by
  cases p <;> rfl

private theorem wrap_eq (state : full.Parser) (head : Head) (ty init : Option full.Parsed)
    (stop : Usize) : wrap state head ty init stop = publish state (node head ty init stop) := by
  rcases head with ⟨⟨saved, mods, first⟩, q, dots, binding, marker⟩
  cases mods <;> cases dots <;> simp only [wrap, child_eq, Std.bind_ok] <;>
    first | rfl | (erw [Std.bind_ok]; rfl)

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots marker ty init : Option Full.Node}
  {head : Head} {binding : Full.Node} {p i : Option full.Parsed} {stop : Usize}

private theorem has_front (valid : head.Valid (specSource src) s t ctx mods dots binding marker) :
    head.front.mods.isSome = mods.isSome := by
  have h := valid.front.2.1
  cases he : head.front.mods with
  | none =>
    rw [he, full.resolveOptionalItems] at h
    cases h
    rfl
  | some items =>
    rw [he, full.resolveOptionalItems] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

theorem wrap_spec {d : Nat} {first last : Initial.Derivation}
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) s t ctx mods dots binding marker)
    (hp : OptionalNode (specSource src) t p ty) (hi : OptionalNode (specSource src) t i init)
    (le : head.q.pos.val ≤ stop.val) (bound : stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ last.tokens) :
    wrap t head p i stop ⦃ next u => Delivers src d (result src s mods first
      (.hit (Full.Node.parameter ctx dots binding marker ty init stop.val) stop.val last))
      next u ⦄ := by
  have rest := valid.rest.getD valid.nameRel
  have enabled := has_front valid
  have lo : (beginAt head).val ≤ stop.val := by
    unfold beginAt
    rw [enabled]
    cases mods with
    | none =>
      have start := valid.lo
      rw [rest.2.1] at start
      exact start.trans le
    | some m => exact (valid.front.2.2 m rfl).2.trans le
  let value := Full.Node.inContext ctx (specSpan (node head p i stop).span) .parameter
    (.optionalMany mods (.optional dots (.optional (some binding)
      (.optional marker (.optional ty (.optional init .nil))))))
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      (node head p i stop) = some value := by
    have identifier := valid.nameRel.2.2
    unfold full.Means at identifier
    have bounds : (node head p i stop).span.start.val ≤ (node head p i stop).span.stop.val ∧
        (node head p i stop).span.stop.val ≤ (specSource src).length := ⟨lo, bound⟩
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, full.resolveParameter, valid.front.2.1, valid.rest.resolve, identifier,
      valid.questionRel.resolve, hp.resolve, hi.resolve, valid.context]
    rfl
  have hit : Full.parameterBindingReply mods
      (.hit (Full.Node.parameter ctx dots binding marker ty init stop.val) stop.val last) =
      .hit value stop.val last := by
    cases mods with
    | none =>
      simp only [value, Full.parameterBindingReply, Full.Node.parameter, node, beginAt,
        enabled, rest.2.1]
      rfl
    | some m =>
      have firstNode := (valid.front.2.2 m rfl).1
      simp only [value, Full.parameterBindingReply, Full.Node.parameter, Full.applyParameterModifiers,
        Full.Node.inContext, node, beginAt, enabled, firstNode]
      rfl
  rw [wrap_eq, result, hit]
  apply WP.spec_mono (publish_spec ext.2.1 h32 decode rfl)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨v, rfl, built⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  exact ⟨ext.trans more, value, stop.val, first.append last, rfl,
    ⟨v, rfl, built⟩, by simp [same, ht, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.parameter_binding
