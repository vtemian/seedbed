import Proofs.TypeScript.Parser.FullMeaning
import Spec.TypeScript.Full.TupleOperandRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple

open Spec.TypeScript

variable {src : Source} {s : full.Parser} {v : Full.Node}

private theorem primitive_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    v.tupleOptional = none := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.primitiveSelect_some.mp hs).1
  simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem modifier_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    v.tupleOptional = none := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.modifierSelect_some.mp hs).1
  simp only [Full.modifierKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

theorem optional_node_spec {id : full.NodeId} (h : full.Means src s id v) :
    optional_node s id ⦃ r => match r with
    | none => v.tupleOptional = none
    | some n => ∃ out, v.tupleOptional = some out ∧
        full.decodeNode src (full.decode src s.nodes.val) n = some out ∧
        n.span.stop.val = v.span.stop ⦄ := by
  obtain ⟨⟨span, context, kind⟩, found, hd⟩ := h.lookup
  unfold optional_node
  apply WP.spec_bind (full.Parser.node_spec s id)
  intro x hx
  rw [hx, found]
  unfold full.decodeNode at hd
  split at hd
  next limits =>
    cases kind
    case JsDocNullableType inner suffix =>
      obtain ⟨child, resolves, rfl⟩ := Option.map_eq_some_iff.mp hd
      cases suffix
      · erw [WP.spec_ok]; rfl
      · have result := (full.resolve_child (a := s) (parent := id) resolves).2
        unfold full.Means at result
        erw [WP.spec_ok]
        refine ⟨_, rfl, ?_, rfl⟩
        rw [full.decodeNode, ite_eq_left limits]
        simp only [result]
        rfl
    all_goals rw [WP.spec_ok]
    case Optional =>
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp hd
      split at rest
      next =>
        obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨action, _, rfl⟩ := Option.map_eq_some_iff.mp tail
        cases action <;> rfl
      next => contradiction
    case KeywordType => exact primitive_leaf hd
    case Modifier => exact modifier_leaf hd
    case Operator =>
      obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp hd
      cases op <;> rfl
    case PrefixUnaryExpression =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodeUnary at hc
      split at hc <;> cases hc
      rfl
    case PostfixUnaryExpression =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodePostfix at hc
      split at hc <;> cases hc
      rfl
    case ModifiedClassMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := full.resolveModifiedClass_some hd
      cases kind <;> try contradiction
      all_goals cases fields; rfl
    case ModifiedTypeMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := full.resolveModifiedMember_some hd
      cases kind <;> try contradiction
      all_goals cases fields; rfl
    case MetaProperty =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodeMeta at hc
      split at hc
      · cases hc; rfl
      · split at hc <;> cases hc
        rfl
    all_goals first
      | cases hd; rfl
      | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hd; rfl
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₁
        rfl
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₂
        rfl
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₃⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₃
        rfl
  next => contradiction

end seedbed_typescript.parser.driver.tuple
