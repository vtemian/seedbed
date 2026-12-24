import Proofs.TypeScript.Parser.FullDeclarationShape
import Proofs.TypeScript.Parser.FullMemberShape
import Proofs.TypeScript.Parser.FullMeaning
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.JSDocParameterEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

variable {src : Source} {s : full.Parser} {v : Full.Node}

private theorem primitive_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    (v.kind == .jSDocOptionalType) = false := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.primitiveSelect_some.mp hs).1
  simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem modifier_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    (v.kind == .jSDocOptionalType) = false := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.modifierSelect_some.mp hs).1
  simp only [Full.modifierKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

theorem is_optional_spec {id : full.NodeId} (h : full.Means src s id v) :
    is_optional s id ⦃ r => r = (v.kind == .jSDocOptionalType) ⦄ := by
  obtain ⟨⟨span, context, kind⟩, found, hd⟩ := h.lookup
  unfold is_optional
  apply WP.spec_bind (full.Parser.node_spec s id)
  intro x hx
  rw [hx, found]
  unfold full.decodeNode at hd
  split at hd
  next limits =>
    cases kind <;> rw [WP.spec_ok]
    case Optional =>
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp hd
      split at rest
      next =>
        obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨action, _, rfl⟩ := Option.map_eq_some_iff.mp tail
        cases action <;> rfl
      next => contradiction
    case KeywordType => exact (primitive_leaf hd).symm
    case Modifier => exact (modifier_leaf hd).symm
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
      cases full.resolveModifiedClass_shape hd <;> rfl
    case ModifiedDeclaration =>
      cases full.resolveModifiedDeclaration_shape hd <;> rfl
    case ModifiedTypeMember =>
      cases full.resolveModifiedMember_shape hd <;> rfl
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

theorem ends_optional_spec {item : cursor.Read} {pos stop : Nat} {x : dispatch.Value}
    (h : dispatch.DocParameterValue src pos s x v stop) (hi : pos ≤ stop)
    (hx : cursor.unpack x = ok (some item)) :
    ends_optional s item.node ⦃ flag => flag = v.endsWithOptionalType ⦄ := by
  obtain ⟨_, eq, valid⟩ := cursor.unpack_spec h.1 hi
  rw [hx] at eq
  cases Option.some.inj (Result.ok_injective eq)
  obtain ⟨_, p, ⟨span, context, tag⟩, «name», ty, kind, found, de⟩ := h
  have same : item.node = p := by
    rcases kind with rfl | ⟨k, rfl⟩ <;> rw [cursor.unpack] at hx <;>
      cases Option.some.inj (Result.ok_injective hx) <;> rfl
  change tag = _ at de
  subst tag
  obtain ⟨n, lookup, decode⟩ := valid.node_rel.2.2.lookup
  rw [same, found] at lookup
  cases lookup
  unfold ends_optional
  apply WP.spec_bind (full.Parser.node_spec s item.node.id)
  intro result read
  rw [read, same, found]
  unfold full.decodeNode at decode
  split at decode
  next =>
    obtain ⟨_, _, child⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨_, resolved, rfl⟩ := Option.map_eq_some_iff.mp child
    exact is_optional_spec (full.resolve_child (a := s) (parent := item.node.id) resolved).2
  next => contradiction

end seedbed_typescript.parser.driver.jsdoc_parameters
