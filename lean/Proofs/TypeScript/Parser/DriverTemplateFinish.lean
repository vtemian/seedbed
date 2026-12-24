import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverTemplateFlavor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

private def tailLeaf : full.Kind → Bool
  | .TemplateTail => true
  | _ => false

private def SpanTail (t : full.Table) (v : Full.Node) : full.Kind → Prop
  | .TemplateSpan _ i | .TemplateLiteralTypeSpan _ i =>
    ∃ lit, full.resolve t i = some lit ∧ v.isTemplateTail = (lit.kind == .templateTail)
  | _ => v.isTemplateTail = false

variable {src : Source} {s : full.Parser} {v : Full.Node} {t : full.Table}

private theorem primitive_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    (v.kind == .templateTail) = false ∧ v.isTemplateTail = false := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.primitiveSelect_some.mp hs).1
  simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

private theorem modifier_leaf {k : TokenKind} {span : Span} {flags : Full.Flags}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    (v.kind == .templateTail) = false ∧ v.isTemplateTail = false := by
  unfold Full.keywordNode at h
  obtain ⟨entry, hs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  have mem := (Full.modifierSelect_some.mp hs).1
  simp only [Full.modifierKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem operator_leaf (op : Full.BinaryOp) (span : Span)
    (fields : Full.Fields Full.Node op.kind.layout) (flags : Full.Flags) :
    (op.kind == .templateTail) = false ∧
      (Full.Node.mk span op.kind fields flags).isTemplateTail = false := by
  cases op <;> exact ⟨rfl, rfl⟩

private theorem decode_tail {n : full.Node} (hd : full.decodeNode src t n = some v) :
    (v.kind == .templateTail) = tailLeaf n.kind ∧ SpanTail t v n.kind := by
  unfold full.decodeNode at hd
  split at hd
  next =>
    cases hk : n.kind <;> simp only [hk] at hd
    case TemplateSpan | TemplateLiteralTypeSpan =>
      obtain ⟨_, _, hl⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨lit, resolve, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact ⟨rfl, lit, resolve, rfl⟩
    case KeywordType => exact primitive_leaf hd
    case Modifier => exact modifier_leaf hd
    case Operator =>
      obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact operator_leaf op _ _ _
    case PrefixUnaryExpression =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodeUnary at hc
      split at hc <;> cases hc
      exact ⟨rfl, rfl⟩
    case PostfixUnaryExpression =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodePostfix at hc
      split at hc <;> cases hc
      exact ⟨rfl, rfl⟩
    case Optional =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      split at hc
      · obtain ⟨_, _, ha⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp ha
        cases a <;> exact ⟨rfl, rfl⟩
      · cases hc
    case ModifiedClassMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := full.resolveModifiedClass_some hd
      cases kind <;> try contradiction
      all_goals cases fields; exact ⟨rfl, rfl⟩
    case ModifiedTypeMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := full.resolveModifiedMember_some hd
      cases kind <;> try contradiction
      all_goals cases fields; exact ⟨rfl, rfl⟩
    case MetaProperty =>
      obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold full.decodeMeta at hc
      split at hc
      · cases hc; exact ⟨rfl, rfl⟩
      · split at hc <;> cases hc
        exact ⟨rfl, rfl⟩
    all_goals
      first
      | cases hd; exact ⟨rfl, rfl⟩
      | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hd
        exact ⟨rfl, rfl⟩
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₁
        exact ⟨rfl, rfl⟩
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₂
        exact ⟨rfl, rfl⟩
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₃⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₃
        exact ⟨rfl, rfl⟩
  next => contradiction

theorem is_tail_spec {id : full.NodeId} (h : full.Means src s id v) :
    is_tail s id ⦃ r => r = v.isTemplateTail ⦄ := by
  obtain ⟨⟨span, context, kind⟩, hn, hd⟩ := h.lookup
  have shape := (decode_tail hd).2
  unfold is_tail
  apply WP.spec_bind (full.Parser.node_spec s id)
  intro x hx
  rw [hx, hn]
  cases kind
  case TemplateSpan | TemplateLiteralTypeSpan =>
    obtain ⟨lit, link, tail⟩ := shape
    have means := (full.resolve_child link).2
    obtain ⟨⟨_, _, k⟩, found, decoded⟩ := means.lookup
    apply WP.spec_bind (full.Parser.node_spec s _)
    intro y hy
    rw [hy, found, tail, (decode_tail decoded).1]
    cases k <;> rw [WP.spec_ok] <;> rfl
  all_goals rw [WP.spec_ok]; exact Eq.symm shape

private def rootNode (f : Flavor) (head : full.NodeId) (spans : list.Head) : full.Node :=
  ⟨⟨spans.start, spans.items.span.stop⟩, spans.context,
    match f with
    | .Ordinary | .Tagged => .TemplateExpression head spans.items
    | .«Type» => .TemplateLiteralType head spans.items⟩

private theorem finish_eq (s : full.Parser) (f : Flavor) (head : full.NodeId) (spans : list.Head) :
    finish s f head spans = publish s (rootNode f head spans) := by
  cases f <;> simp only [finish, Std.bind_ok] <;> rfl

theorem finish_spec (f : Flavor) (head : full.NodeId) (spans : list.Head) (ctx : Initial.Context)
    (opening : Token) (values : List Full.Node) (stop : Nat)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hc : spans.context = full.project ctx)
    (hs : opening.span.start = spans.start.val)
    (means : full.Means src s head (Full.Node.inContext ctx opening.span .templateHead Full.templateFields))
    (valid : spans.Valid src s ⟨⟨opening.span.stop, stop⟩, values, false⟩) :
    finish s f head spans ⦃ next out =>
      Published src s (Full.Node.template f.target ctx opening values stop) stop next out ⦄ := by
  have stopEq : stop = spans.items.span.stop.val := congrArg Span.stop valid.rel.span
  subst stop
  have bounds : (rootNode f head spans).span.start.val ≤ (rootNode f head spans).span.stop.val ∧
      (rootNode f head spans).span.stop.val ≤ src.length :=
    ⟨valid.lo.trans valid.rel.bounds.1, valid.rel.bounds.2⟩
  rw [finish_eq]
  refine publish_spec h h32 ?_ ?_
  · unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    cases f <;> simp only [rootNode, hc, means, valid.rel.2, Full.Node.template,
      Flavor.target, hs] <;> rfl
  · cases f <;> change (⟨opening.span.start, spans.items.span.stop.val⟩ : Span) =
        ⟨spans.start.val, spans.items.span.stop.val⟩ <;> rw [hs]

end seedbed_typescript.parser.driver.template
