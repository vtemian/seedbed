import Proofs.TypeScript.Parser.DriverJsxContext
import Proofs.TypeScript.Parser.FullDeclarationShape
import Proofs.TypeScript.Parser.FullMemberShape
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_key

open Spec.TypeScript

inductive Shape where
  | ident | thisWord | qualified | member | opening | closing | single | other

def label (v : Full.Node) : Shape :=
  match v.kind with
  | .identifier => .ident
  | .thisKeyword => .thisWord
  | .jsxNamespacedName => .qualified
  | .propertyAccessExpression => if v.flags.optionalChain then .other else .member
  | .jsxOpeningElement => .opening
  | .jsxSelfClosingElement => .single
  | .jsxClosingElement => .closing
  | _ => .other

def actual : full.Kind → Shape
  | .Identifier => .ident
  | .ThisKeyword => .thisWord
  | .JsxNamespacedName .. => .qualified
  | .PropertyAccessExpression .. => .member
  | .JsxOpeningElement .. => .opening
  | .JsxSelfClosingElement .. => .single
  | .JsxClosingElement .. => .closing
  | _ => .other

variable {src : Source} {s : full.Parser} {v : Full.Node} {i : full.NodeId}

private theorem primitive_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    label v = .other := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.primitiveSelect_some.mp hs).1
  simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem modifier_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    label v = .other := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.modifierSelect_some.mp hs).1
  simp only [Full.modifierKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl


theorem decoded {span : text.Span} {kind : full.Kind} {ctx : full.Context} {t : full.Table}
    (hd : full.decodeNode src t ⟨span, ctx, kind⟩ = some v) : label v = actual kind := by
  unfold full.decodeNode at hd
  split at hd
  next =>
    cases kind
    case ModifiedClassMember =>
      cases full.resolveModifiedClass_shape hd <;> rfl
    case ModifiedDeclaration =>
      cases full.resolveModifiedDeclaration_shape hd <;> rfl
    case ModifiedTypeMember =>
      cases full.resolveModifiedMember_shape hd <;> rfl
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


theorem ident_node {ctx : Initial.Context} {span : Span}
    (hm : full.Means src s i (.inContext ctx span .identifier (.derived .nil))) :
    ∃ node, full.Parser.node s i = ok (some node) ∧ node.kind = .Identifier ∧
      span = specSpan node.span := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : Shape.ident = actual k := decoded dec
  exact ⟨_, eq.trans (congrArg ok (same.trans found)),
    by cases k <;> first | contradiction | rfl, full.decodeNode_span dec⟩

theorem self_node {ctx : Initial.Context} {span : Span}
    (hm : full.Means src s i (.inContext ctx span .thisKeyword .nil)) :
    ∃ node, full.Parser.node s i = ok (some node) ∧ node.kind = .ThisKeyword ∧
      span = specSpan node.span := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : Shape.thisWord = actual k := decoded dec
  exact ⟨_, eq.trans (congrArg ok (same.trans found)),
    by cases k <;> first | contradiction | rfl, full.decodeNode_span dec⟩

theorem part_node {ctx : Initial.Context} {span : Span} {base tail : Full.Node} {ns : Bool}
    (hm : full.Means src s i
      (if ns then .inContext ctx span .jsxNamespacedName (.child base (.child tail .nil))
       else .inContext ctx span .propertyAccessExpression
         (.child base (.optional none (.child tail .nil))))) :
    ∃ node left right, full.Parser.node s i = ok (some node) ∧
      node.kind = (if ns then .JsxNamespacedName left right else .PropertyAccessExpression left right) ∧
      left.val < i.val ∧ full.Means src s left base ∧ full.Means src s right tail := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : (if ns then Shape.qualified else Shape.member) = actual k := by
    cases ns <;> exact decoded dec
  cases ns <;> cases k <;> try contradiction
  all_goals
    unfold full.decodeNode at dec
    split at dec
    next =>
      obtain ⟨x, lhs, rest⟩ := Option.bind_eq_some_iff.mp dec
      obtain ⟨y, rhs, pair⟩ := Option.map_eq_some_iff.mp rest
      have children : [x, y] = [base, tail] := congrArg Full.Node.children pair
      obtain ⟨rfl, last⟩ := List.cons.inj children
      obtain ⟨rfl, _⟩ := List.cons.inj last
      exact ⟨_, _, _, eq.trans (congrArg ok (same.trans found)), rfl, (full.resolve_child lhs).1,
        (full.resolve_child lhs).2, (full.resolve_child rhs).2⟩
    next => contradiction

theorem opening_node (hm : full.Means src s i v) (kind : v.kind = .jsxOpeningElement) :
    ∃ sp c id args attrs, full.Parser.node s i =
      ok (some ⟨sp, c, .JsxOpeningElement id args attrs⟩) ∧ full.Means src s id v.jsxName := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : Shape.opening = actual k := by rw [← decoded dec, label, kind]
  cases k <;> try contradiction
  unfold full.decodeNode at dec
  split at dec
  next =>
    obtain ⟨_, lhs, rest⟩ := Option.bind_eq_some_iff.mp dec
    obtain ⟨_, _, rhs⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp rhs
    exact ⟨_, _, _, _, _, eq.trans (congrArg ok (same.trans found)), (full.resolve_child lhs).2⟩
  next => contradiction

theorem single_node (hm : full.Means src s i v) (kind : v.kind = .jsxSelfClosingElement) :
    ∃ sp c id args attrs, full.Parser.node s i =
      ok (some ⟨sp, c, .JsxSelfClosingElement id args attrs⟩) := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : Shape.single = actual k := by rw [← decoded dec, label, kind]
  cases k <;> try contradiction
  exact ⟨_, _, _, _, _, eq.trans (congrArg ok (same.trans found))⟩

theorem closing_node (hm : full.Means src s i v) (kind : v.kind = .jsxClosingElement) :
    ∃ sp c id, full.Parser.node s i = ok (some ⟨sp, c, .JsxClosingElement id⟩) ∧
      full.Means src s id v.jsxName := by
  obtain ⟨⟨sp, c, k⟩, found, dec⟩ := hm.lookup
  obtain ⟨_, eq, same⟩ := file.result_of_spec (full.Parser.node_spec s i)
  have shape : Shape.closing = actual k := by rw [← decoded dec, label, kind]
  cases k <;> try contradiction
  unfold full.decodeNode at dec
  split at dec
  next =>
    obtain ⟨_, lhs, rfl⟩ := Option.map_eq_some_iff.mp dec
    exact ⟨_, _, _, eq.trans (congrArg ok (same.trans found)), (full.resolve_child lhs).2⟩
  next => contradiction

end seedbed_typescript.parser.driver.jsx_key
