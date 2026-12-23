import Proofs.TypeScript.Parser.DriverConditionalTypeArm
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {check : Full.Node} {first tail : Initial.Derivation} {pos : Usize}


private theorem Ready.emit_spec (h : Ready src s t head ctx check first tail pos)
    (bound yes : full.NodeId) (no : cursor.Read) (b y n : Full.Node)
    (hb : full.Means (specSource src) t bound b) (hy : full.Means (specSource src) t yes y)
    (hn : no.Valid (specSource src) head.q.pos.val t n pos.val) :
    emit t head bound yes no ⦃ next u => goal src s head first tail
      (.hit (Full.Node.conditionalType ctx check b y n) pos.val {}) next u ⦄ := by
  let node : full.Node := ⟨⟨head.check.node.span.start, no.node.span.stop⟩, head.q.context,
    .ConditionalType head.check.node.id bound yes no.node.id⟩
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length :=
    ⟨h.lo.trans hn.lo, hn.gap.trans hn.bound⟩
  have hc := h.rel.2.2
  obtain ⟨_, ns, hm⟩ := hn.node_rel
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.Node.conditionalType ctx check b y n) := by
    unfold full.Means at hc hb hy hm
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, hc, hb, hy, hm, h.context, Full.Node.conditionalType, h.rel.2.1, ns]
    rfl
  have span : (Full.Node.conditionalType ctx check b y n).span = specSpan node.span := by
    rw [Full.Node.conditionalType, h.rel.2.1, ns]
    rfl
  apply WP.spec_mono (cursor.publish_spec h.ext.2.1 h.width hd span hn.lo hn.gap hn.bound)
  rintro ⟨k, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  apply Delivers.done
  refine ⟨h.ext.trans more, _, _, _, rfl, by rw [hn.end_eq]; exact rel, ?_⟩
  simp [same, h.tokens, Initial.Derivation.append]

private theorem after_yes_spec (h : Ready src s t head ctx check first tail pos)
    (bound : full.NodeId) (yes : cursor.Read) (b y : Full.Node)
    (hb : full.Means (specSource src) t bound b)
    (hy : yes.Valid (specSource src) head.q.pos.val t y pos.val) :
    after_yes src t head bound yes ⦃ next u => goal src s head first tail
      (Full.conditionalFalseType (specSource src) ctx (calls src head) check b y pos.val)
      next u ⦄ := by
  have eq : pos = yes.stop := UScalar.eq_of_val_eq hy.end_eq
  subst pos
  refine h.arm_spec (.No bound yes.node.id) (fun n stop =>
    .hit (Full.Node.conditionalType ctx check b y n) stop {}) ?_
  intro u no n last more ready hn
  exact ready.emit_spec bound yes.node.id no b y n (hb.grow more.2.2.1) (hy.grow more).node_rel.2.2 hn

private theorem after_bound_spec (h : Ready src s t head ctx check first tail pos)
    (bound : cursor.Read) (b : Full.Node) (hb : bound.Valid (specSource src) head.q.pos.val t b pos.val) :
    after_bound src t head bound ⦃ next u => goal src s head first tail
      (Full.conditionalTrueType (specSource src) ctx (calls src head) check b pos.val)
      next u ⦄ := by
  have eq : pos = bound.stop := UScalar.eq_of_val_eq hb.end_eq
  subst pos
  refine h.arm_spec (.Yes bound.node.id)
    (Full.conditionalFalseType (specSource src) ctx (calls src head) check b) ?_
  intro u yes y last more ready hy
  exact after_yes_spec ready bound.node.id yes b y (hb.grow more).node_rel.2.2 hy

theorem body_spec (h : Ready src s t head ctx check first tail head.q.pos) :
    body src t head ⦃ next u => goal src s head first tail
      (Full.conditionalTypeBody (specSource src) ctx (calls src head) check head.q.pos.val)
      next u ⦄ := by
  refine h.operand_spec .Bound
    (Full.conditionalTrueType (specSource src) ctx (calls src head) check) ?_
  intro u bound b last _ ready hb
  exact after_bound_spec ready bound b hb

end seedbed_typescript.parser.driver.conditional_type
