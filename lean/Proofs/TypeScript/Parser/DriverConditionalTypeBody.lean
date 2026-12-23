import Proofs.TypeScript.Parser.DriverConditionalTypeArm
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {check : Full.Node} {first tail : Initial.Derivation} {pos : Usize}


private theorem Ready.emit_spec (h : Ready src s t head ctx check first tail pos)
    (bound yes : full.NodeId) (no : full.Parsed) (b y n : Full.Node)
    (hb : full.Means (specSource src) t bound b) (hy : full.Means (specSource src) t yes y)
    (hn : full.NodeRel (specSource src) t no n pos.val) :
    emit t head bound yes no ⦃ next u => goal src s head first tail
      (.hit (Full.Node.conditionalType ctx check b y n) pos.val {}) next u ⦄ := by
  let node : full.Node := ⟨⟨head.check.span.start, no.span.stop⟩, head.q.context,
    .ConditionalType head.check.id bound yes no.id⟩
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length :=
    ⟨h.lo.trans hn.1.le, hn.1.ge.trans h.hi⟩
  have hc := h.rel.2.2
  obtain ⟨stop, ns, hm⟩ := hn
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.Node.conditionalType ctx check b y n) := by
    unfold full.Means at hc hb hy hm
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, hc, hb, hy, hm, h.context, Full.Node.conditionalType, h.rel.2.1, ns]
    rfl
  have span : (Full.Node.conditionalType ctx check b y n).span = specSpan node.span := by
    rw [Full.Node.conditionalType, h.rel.2.1, ns]
    rfl
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width hd span)
  rintro ⟨k, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  apply Delivers.done
  refine ⟨h.ext.trans more, _, _, _, rfl, ⟨p, rfl, by rw [stop]; exact rel⟩, ?_⟩
  simp [same, h.tokens, Initial.Derivation.append]

private theorem after_yes_spec (h : Ready src s t head ctx check first tail pos)
    (bound : full.NodeId) (yes : full.Parsed) (b y : Full.Node)
    (hb : full.Means (specSource src) t bound b)
    (hy : full.NodeRel (specSource src) t yes y pos.val) :
    after_yes src t head bound yes ⦃ next u => goal src s head first tail
      (Full.conditionalFalseType (specSource src) ctx (calls src head) check b y pos.val)
      next u ⦄ := by
  have eq : pos = yes.span.stop := UScalar.eq_of_val_eq hy.1
  subst pos
  refine h.arm_spec (.No bound yes.id) (fun n stop =>
    .hit (Full.Node.conditionalType ctx check b y n) stop {}) ?_
  intro u no n last more ready hn
  exact ready.emit_spec bound yes.id no b y n (hb.grow more.2.2.1) (hy.grow more).2.2 hn

private theorem after_bound_spec (h : Ready src s t head ctx check first tail pos)
    (bound : full.Parsed) (b : Full.Node) (hb : full.NodeRel (specSource src) t bound b pos.val) :
    after_bound src t head bound ⦃ next u => goal src s head first tail
      (Full.conditionalTrueType (specSource src) ctx (calls src head) check b pos.val)
      next u ⦄ := by
  have eq : pos = bound.span.stop := UScalar.eq_of_val_eq hb.1
  subst pos
  refine h.arm_spec (.Yes bound.id)
    (Full.conditionalFalseType (specSource src) ctx (calls src head) check b) ?_
  intro u yes y last more ready hy
  exact after_yes_spec ready bound.id yes b y (hb.grow more).2.2 hy

theorem body_spec (h : Ready src s t head ctx check first tail head.q.pos) :
    body src t head ⦃ next u => goal src s head first tail
      (Full.conditionalTypeBody (specSource src) ctx (calls src head) check head.q.pos.val)
      next u ⦄ := by
  refine h.operand_spec .Bound
    (Full.conditionalTrueType (specSource src) ctx (calls src head) check) ?_
  intro u bound b last _ ready hb
  exact after_bound_spec ready bound b hb

end seedbed_typescript.parser.driver.conditional_type
