import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups_static

open Spec.TypeScript

variable {src : Source} {s : full.Parser}

def Query.kind : Query → Full.Kind
  | .Async => .asyncKeyword
  | .Static => .staticKeyword
  | .Declare => .declareKeyword
  | .Export => .exportKeyword
  | .Default => .defaultKeyword
  | .Accessor => .accessorKeyword
  | .Identifier => .identifier

def findKind (a : Query) : Full.Kind → Bool
  | .asyncKeyword => match a with | .Async => true | _ => false
  | .staticKeyword => match a with | .Static => true | _ => false
  | .declareKeyword => match a with | .Declare => true | _ => false
  | .exportKeyword => match a with | .Export => true | _ => false
  | .defaultKeyword => match a with | .Default => true | _ => false
  | .accessorKeyword => match a with | .Accessor => true | _ => false
  | .identifier => match a with | .Identifier => true | _ => false
  | _ => false

def findKeyword (a : Query) (v : Full.Node) : Bool := findKind a v.kind

theorem findKeyword_eq (a : Query) :
    findKeyword a = fun v => v.kind == a.kind := by
  funext v
  unfold findKeyword
  cases v.kind <;> cases a <;> rfl

def findToken (a : Query) (k : TokenKind) : Bool :=
  match a with
  | .Async => k == .kwAsync
  | .Static => k == .kwStatic
  | .Declare => k == .kwDeclare
  | .Export => k == .kwExport
  | .Default => k == .kwDefault
  | .Accessor => k == .kwAccessor
  | .Identifier => false

private theorem primitive_leaf (a : Query) {k : TokenKind} {span : Span} {flags : Full.Flags}
    {v : Full.Node} (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    findKeyword a v = false := by
  have leaves : ∀ x ∈ Full.primitiveKeywords, findKind a x.kind = false := by
    cases a <;> decide +kernel
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact leaves entry (Full.primitiveSelect_some.mp hs).1

private theorem modifier_leaf (a : Query) {k : TokenKind} {span : Span} {flags : Full.Flags}
    {v : Full.Node} (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    findKeyword a v = findToken a k := by
  have leaves : ∀ x ∈ Full.modifierKeywords ++ [Full.staticModifier],
      findKind a x.kind = findToken a x.token := by cases a <;> decide +kernel
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨mem, key⟩ := Full.modifierSelect_some.mp hs
  rw [key]
  exact leaves entry mem

private def wanted (a : Query) : full.Kind → Bool
  | .AsyncKeyword => findKind a .asyncKeyword
  | .Identifier => findKind a .identifier
  | .Modifier k => findToken a (specTokenKind k)
  | _ => false

private theorem selected_eq (a : Query) {id : full.NodeId} {span : text.Span} {context : full.Context}
    {k : full.Kind}
    (h : full.Parser.node s id = ok (some ⟨span, context, k⟩)) :
    selected s id a = ok (wanted a k) := by
  rw [selected, h, Std.bind_ok]
  cases k <;> try rfl
  case Identifier => cases a <;> rfl
  case AsyncKeyword => cases a <;> rfl
  case Modifier key =>
    cases a <;> simp only [async_keyword, identifier, kind_eq, Bool.false_eq_true,
      ↓reduceIte, Std.bind_ok] <;> cases key <;> rfl

theorem selected_spec (a : Query) {id : full.NodeId} {v : Full.Node} (h : full.Means src s id v) :
    selected s id a ⦃ r => r = findKeyword a v ⦄ := by
  obtain ⟨⟨span, context, kind⟩, found, hd⟩ := h.lookup
  obtain ⟨_, hx, rfl⟩ := file.result_of_spec (full.Parser.node_spec s id)
  rw [found] at hx
  rw [selected_eq a hx, WP.spec_ok]
  unfold full.decodeNode at hd
  split at hd
  next =>
    cases kind
    case Modifier => exact (modifier_leaf a hd).symm
    case Identifier | AsyncKeyword => cases hd; rfl
    case KeywordType => exact (primitive_leaf a hd).symm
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
        obtain ⟨action, _, rfl⟩ := Option.map_eq_some_iff.mp ha
        cases action <;> rfl
      · cases hc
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

private theorem loop_spec (a : Query) (items : full.Items) (i : Usize) (vs : List Full.Node)
    (h : full.Resolved src s (items.values.val.drop i.val) vs) :
    any_loop s items a i ⦃ r => r = vs.any (findKeyword a) ⦄ := by
  unfold any_loop
  dsimp only
  split
  · have hi : i.val < items.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at h
    obtain ⟨v, rest, rfl, head, tail⟩ := resolved_cons h
    step as ⟨id, hid⟩
    rw [hid, List.any_cons]
    step with selected_spec a head as ⟨b, hb⟩
    rw [hb]
    cases (findKeyword a) v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, hj⟩
      exact loop_spec a items j rest (by rw [hj]; exact tail)
    · simp
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at h
    simp [full.Resolved, full.resolveMany] at h
    subst vs
    simp
termination_by items.values.val.length - i.val
decreasing_by scalar_decr_tac

theorem any_spec (a : Query) {items : full.Items} {v : Initial.Items Full.Node} {stop : Nat}
    (h : full.ItemsRel src s items v stop) :
    any s items a = ok (v.values.any (findKeyword a)) := by
  have resolved := h.2
  rw [full.resolveItems, ite_eq_left h.bounds] at resolved
  obtain ⟨vs, values, rfl⟩ := Option.map_eq_some_iff.mp resolved
  have start : full.Resolved src s (items.values.val.drop (0#usize).val) vs := values
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (loop_spec a items 0#usize vs start)
  exact eq

theorem contains_spec {items : full.Items} {v : Initial.Items Full.Node} {stop : Nat}
    (h : full.ItemsRel src s items v stop) :
    contains s items = ok (v.values.any Full.isStaticModifier) := by
  rw [contains, search]
  rw [any_spec .Static h, findKeyword_eq]
  rfl

theorem async_spec {items : full.Items} {v : Initial.Items Full.Node} {stop : Nat}
    (h : full.ItemsRel src s items v stop) :
    search s items true = ok (v.values.any fun n => n.kind == .asyncKeyword) := by
  rw [search]
  rw [any_spec .Async h, findKeyword_eq]
  rfl

end seedbed_typescript.parser.driver.groups_static
