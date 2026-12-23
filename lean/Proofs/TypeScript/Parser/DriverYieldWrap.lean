import Proofs.TypeScript.Parser.FullRecord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

def Published (src : Source) (s : full.Parser) (v : Full.Node) (stop : Nat)
    (next : Step) (out : full.Parser) : Prop :=
  full.Extends s out ∧ out.log = s.log ∧
    ((next = .Done (.Err (.Parse .TooLarge)) ∧ U32.max < out.nodes.val.length) ∨
      ∃ p, next = .Done (.Ok (.Node p)) ∧ full.NodeRel src out p v stop)

variable {src : Source} {s : full.Parser} {v : Full.Node} {n : full.Node}
  {p : full.Parsed} {stop : Nat}

private theorem push_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) :
    full.Parser.push s n ⦃ r out => full.Extends s out ∧ out.log = s.log ∧
      ((r = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
        ∃ item, r = .Ok item ∧ full.NodeRel src out item v n.span.stop.val) ⦄ := by
  apply WP.spec_mono (full.Parser.push_spec s n h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, size⟩ | ⟨id, rfl, hi, _, hm, ht, hn⟩)
  · exact ⟨.refl h, rfl, Or.inl ⟨rfl, size⟩⟩
  · refine ⟨⟨hm, ht ▸ h, ?_, by simp [ht]⟩, ht, Or.inr ⟨_, rfl, rfl, span, ?_⟩⟩
    · rw [hn]
      exact List.prefix_append ..
    · rw [full.Means, hn, full.resolve_push src _ hi]
      exact decode

theorem publish_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) :
    publish s n ⦃ next out => Published src s v n.span.stop.val next out ⦄ := by
  unfold publish
  apply WP.spec_bind (push_spec h h32 decode span)
  rintro ⟨r, out⟩ ⟨ext, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · simp [failed]
    exact ⟨ext, log, Or.inl ⟨rfl, size⟩⟩
  · simp
    exact ⟨ext, log, Or.inr ⟨item, rfl, rel⟩⟩

theorem publish_bare_spec (ctx : Initial.Context) (span : text.Span)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (bounds : span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.length) :
    publish s ⟨span, full.project ctx, .YieldExpression none none⟩ ⦃ next out =>
      Published src s (Full.Node.inContext ctx (specSpan span) .yieldExpression
        (.optional none (.optional none .nil))) span.stop.val next out ⦄ := by
  refine publish_spec h h32 ?_ rfl
  rw [full.decodeNode, ite_eq_left bounds]
  rfl

def yieldOperator (ctx : Initial.Context) : Operand → Option Full.Node
  | .Direct _ => none
  | .Delegate span => some (Full.Node.inContext ctx (specSpan span) .asteriskToken .nil)

def wrapped (ctx : Initial.Context) (head : Head) (value : Full.Node) : Full.Node :=
  Full.Node.inContext ctx ⟨head.start.val, value.span.stop⟩ .yieldExpression
    (.optional (yieldOperator ctx head.operand) (.optional (some value) .nil))

private theorem publish_wrapped (head : Head) (ctx : Initial.Context) (id : Option full.NodeId)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (child : full.NodeRel src s p v stop) (lo : head.start.val ≤ stop)
    (star : full.resolveOptional (full.decode src s.nodes.val) id = some (yieldOperator ctx head.operand)) :
    publish s ⟨⟨head.start, p.span.stop⟩, full.project ctx, .YieldExpression id (some p.id)⟩
      ⦃ next out => Published src s (wrapped ctx head v) stop next out ⦄ := by
  obtain ⟨rfl, span, means⟩ := child
  have hi := means.bounds.2
  rw [span] at hi
  have bounds : head.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length := ⟨lo, hi⟩
  have value : full.resolveOptional (full.decode src s.nodes.val) (some p.id) = some (some v) := by
    unfold full.Means at means
    rw [full.resolveOptional, means]
    rfl
  refine publish_spec h h32 ?_ ?_
  · rw [full.decodeNode, ite_eq_left bounds]
    simp only [star, value, wrapped, span]
    rfl
  · rw [wrapped, span]
    rfl

theorem wrap_spec (head : Head) (ctx : Initial.Context)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hc : head.context = full.project ctx)
    (child : full.NodeRel src s p v stop) (lo : head.start.val ≤ stop)
    (star : ∀ span, head.operand = .Delegate span →
      span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.length) :
    wrap s head p ⦃ next out => Published src s (wrapped ctx head v) stop next out ⦄ := by
  unfold wrap
  cases ho : head.operand with
  | Direct q =>
    simp only [Std.bind_ok, hc]
    exact publish_wrapped head ctx none h h32 child lo (by rw [ho]; rfl)
  | Delegate span =>
    simp only [hc]
    let op := Full.Node.inContext ctx (specSpan span) .asteriskToken .nil
    let node : full.Node := ⟨span, full.project ctx, .Operator .Star⟩
    have hd : full.decodeNode src (full.decode src s.nodes.val) node = some op := by
      rw [full.decodeNode, ite_eq_left (star span ho)]
      rfl
    apply WP.spec_bind (push_spec h h32 hd rfl)
    rintro ⟨r, t⟩ ⟨ext, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · simp [failed]
      exact ⟨ext, log, Or.inl ⟨rfl, size⟩⟩
    · have resolved : full.resolveOptional (full.decode src t.nodes.val) (some item.id) =
          some (yieldOperator ctx head.operand) := by
        have means := rel.2.2
        unfold full.Means at means
        rw [ho, full.resolveOptional, means]
        rfl
      apply WP.spec_mono (publish_wrapped head ctx (some item.id) ext.2.1 h32
        (child.grow ext) lo resolved)
      rintro ⟨next, out⟩ ⟨ext', log', result⟩
      exact ⟨ext.trans ext', log'.trans log, result⟩

end seedbed_typescript.parser.driver.yield_expression
