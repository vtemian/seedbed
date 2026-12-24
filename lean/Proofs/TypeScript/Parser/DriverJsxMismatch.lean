import Proofs.TypeScript.Parser.DriverJsxKey
import Proofs.TypeScript.Parser.DriverJsxCommon
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_pair

open Spec.TypeScript

open jsx

structure Open.Valid (src : Source) (s : full.Parser) (head : Open) (ctx : Initial.Context)
    (v : Full.Node) : Prop where
  node : full.NodeRel src s head.tag v head.tag.span.stop.val
  kind : match head.name with
    | none => head.lead.q.context = full.project ctx
    | some id => Linked src s head.lead.q.context ctx ∧ full.Means src s id v.jsxName ∧
        Full.JsxName v.jsxName ∧ v.span.start < v.span.stop

variable {src : Slice U8} {s t : full.Parser} {head : Open} {ctx : Initial.Context}
  {v last : Full.Node} {p : full.Parsed}

theorem Open.Valid.grow (h : head.Valid (specSource src) s ctx v) (ext : full.Extends s t) :
    head.Valid (specSource src) t ctx v := by
  refine ⟨h.node.grow ext, ?_⟩
  have eq := h.kind
  cases e : head.name <;> rw [e] at eq
  case none => exact eq
  case some id =>
    rcases eq with ⟨link, hm, shape, gt⟩
    exact ⟨link.grow ext, hm.grow ext.2.2.1, shape, gt⟩

theorem Open.Valid.strip_eq (h : head.Valid (specSource src) s ctx v) :
    strip head.lead.q = ok { head.lead.q with context := full.project ctx } := by
  have hk := h.kind
  cases e : head.name with
  | none =>
    rw [e] at hk
    have hc : head.lead.q.context = full.project ctx := hk
    rw [strip_plain hc, ← hc]
  | some id =>
    rw [e] at hk
    exact Linked.strip_eq hk.1

theorem absent_spec (h : head.Valid (specSource src) s ctx v) :
    ∃ offset, absent s head = ok (.Done (.Err (.Parse (.SyntaxError offset)))) ∧
      offset.val = if head.name.isSome then v.jsxName.span.start else head.lead.q.pos.val := by
  have kind := h.kind
  cases e : head.name with
  | none => exact ⟨_, by simp [absent, e, failed], rfl⟩
  | some id =>
    rw [e] at kind
    obtain ⟨node, found, dec⟩ := kind.2.1.lookup
    obtain ⟨_, get, same⟩ := file.result_of_spec (full.Parser.node_spec s id)
    refine ⟨node.span.start, ?_, ?_⟩
    · simp [absent, e, get, same, found, failed]
    rw [full.decodeNode_span dec]
    rfl

private theorem parent_eq (link : Linked (specSource src) s head.lead.q.context ctx)
    (other : full.NodeId) (hm : full.Means (specSource src) s other last)
    (shape : Full.JsxName last) :
    parent_match src s head other =
    ok (match ctx.flags.jsxEntry with
        | .child key => key == last.jsxKey (specSource src)
        | _ => false) := by
  unfold parent_match
  cases link with
  | plain hc external =>
    rw [hc]
    cases e : ctx.flags.jsxEntry <;> simp only [full.project, e, full.projectEntry]
    all_goals first | rfl | skip
    next key =>
      rw [external key e]
      simp [Ne.symm (shape.key_nonempty (specSource src))]
  | parent hc entry parent form =>
    rw [hc, entry]
    exact jsx_key.equal_parent parent hm form shape

theorem mismatch_spec {id : full.NodeId} (h : head.Valid (specSource src) s ctx v)
    (hid : head.name = some id) (rel : full.NodeRel (specSource src) s p last p.span.stop.val)
    (shape : last.kind = .jsxClosingElement ∧ Full.JsxName last.jsxName ∧
      last.span.start + 2 ≤ last.span.stop) (items : Initial.Items Full.Node) :
    mismatch src s head id p ⦃ r => r.map UScalar.val =
      Full.jsxPairIssue (specSource src) ctx v (some (items, some last)) ⦄ := by
  have valid := h.kind
  rw [hid] at valid
  obtain ⟨linked, «name», form, growth⟩ := valid
  obtain ⟨sp, c, other, node, closer⟩ := jsx_key.closing_node rel.2.2 shape.1
  have parent := parent_eq (head := head) linked other closer shape.2.1
  simp only [mismatch, node, Std.bind_ok, jsx_key.equal_spec «name» closer form shape.2.1,
    Full.jsxPairIssue]
  cases Full.jsxNamesMatch (specSource src) v.jsxName last.jsxName
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  have width := shape.2.2
  rw [rel.2.1] at width
  rw [h.node.2.1] at growth
  simp only [specSpan] at width growth
  rw [parent, Std.bind_ok, rel.2.1, h.node.2.1]
  cases entry : ctx.flags.jsxEntry <;> simp only [specSpan, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | step; simp; scalar_tac
    | split <;> step <;> simp <;> scalar_tac

end seedbed_typescript.parser.driver.jsx_pair
