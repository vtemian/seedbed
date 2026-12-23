import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups_static

open Spec.TypeScript

variable {src : Source} {s : full.Parser}

private theorem primitive_leaf {k : TokenKind} {span : Span} {flags : Full.Flags} {v : Full.Node}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    Full.isStaticModifier v = false := by
  have leaves : ∀ x ∈ Full.primitiveKeywords, (x.kind == Full.Kind.staticKeyword) = false := by
    decide +kernel
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact leaves entry (Full.primitiveSelect_some.mp hs).1

private theorem modifier_leaf {k : TokenKind} {span : Span} {flags : Full.Flags} {v : Full.Node}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    Full.isStaticModifier v = (k == .kwStatic) := by
  have leaves : ∀ x ∈ Full.modifierKeywords ++ [Full.staticModifier],
      (x.kind == Full.Kind.staticKeyword) = (x.token == TokenKind.kwStatic) := by decide +kernel
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨mem, key⟩ := Full.modifierSelect_some.mp hs
  rw [key]
  exact leaves entry mem

private theorem modifier_eq {id : full.NodeId} {span : text.Span} {context : full.Context}
    {k : token.TokenKind}
    (h : full.Parser.node s id = ok (some ⟨span, context, .Modifier k⟩)) :
    is_static s id = ok (specTokenKind k == .kwStatic) := by
  rw [is_static, h, Std.bind_ok]
  cases k <;> rfl

private theorem is_static_spec {id : full.NodeId} {v : Full.Node} (h : full.Means src s id v) :
    is_static s id ⦃ r => r = Full.isStaticModifier v ⦄ := by
  obtain ⟨⟨span, context, kind⟩, found, hd⟩ := h.lookup
  obtain ⟨_, hx, rfl⟩ := file.result_of_spec (full.Parser.node_spec s id)
  rw [found] at hx
  rw [is_static, hx, Std.bind_ok]
  unfold full.decodeNode at hd
  split at hd
  next =>
    cases kind
    case Modifier =>
      have eq := modifier_eq hx
      rw [is_static, hx, Std.bind_ok] at eq
      rw [eq, modifier_leaf hd, WP.spec_ok]
    all_goals rw [WP.spec_ok]
    case KeywordType => exact (primitive_leaf hd).symm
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
    case Optional =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      split at hc
      · obtain ⟨_, _, ha⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp ha
        cases a <;> rfl
      · cases hc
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

private theorem resolved_cons {id : full.NodeId} {ids : List full.NodeId} {vs : List Full.Node}
    (h : full.Resolved src s (id :: ids) vs) :
    ∃ v rest, vs = v :: rest ∧ full.Means src s id v ∧ full.Resolved src s ids rest := by
  unfold full.Resolved full.resolveMany at h
  rw [List.mapM_cons] at h
  cases head : full.resolve (full.decode src s.nodes.val) id with
  | none => simp [head] at h
  | some v =>
    cases tail : ids.mapM (full.resolve (full.decode src s.nodes.val)) with
    | none => simp [head, tail] at h
    | some rest =>
      simp [head, tail] at h
      subst vs
      exact ⟨v, rest, rfl, head, tail⟩

private theorem loop_spec (items : full.Items) (i : Usize) (vs : List Full.Node)
    (h : full.Resolved src s (items.values.val.drop i.val) vs) :
    contains_loop s items i ⦃ r => r = vs.any Full.isStaticModifier ⦄ := by
  unfold contains_loop
  dsimp only
  split
  · have hi : i.val < items.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at h
    obtain ⟨v, rest, rfl, head, tail⟩ := resolved_cons h
    step as ⟨id, hid⟩
    rw [hid, List.any_cons]
    step with is_static_spec head as ⟨b, hb⟩
    rw [hb]
    cases Full.isStaticModifier v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, hj⟩
      exact loop_spec items j rest (by rw [hj]; exact tail)
    · simp
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at h
    simp [full.Resolved, full.resolveMany] at h
    subst vs
    simp
termination_by items.values.val.length - i.val
decreasing_by scalar_decr_tac

theorem contains_spec {items : full.Items} {v : Initial.Items Full.Node} {stop : Nat}
    (h : full.ItemsRel src s items v stop) :
    contains s items = ok (v.values.any Full.isStaticModifier) := by
  have resolved := h.2
  rw [full.resolveItems, ite_eq_left h.bounds] at resolved
  obtain ⟨vs, values, rfl⟩ := Option.map_eq_some_iff.mp resolved
  have start : full.Resolved src s (items.values.val.drop (0#usize).val) vs := values
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (loop_spec items 0#usize vs start)
  exact eq

end seedbed_typescript.parser.driver.groups_static
