import Proofs.TypeScript.Parser.DriverTypeParameterPublish
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.InferTypeRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (keyword : Token) (ident : Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.q.context = full.project ctx
  valid : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.q.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  start : head.start.val = keyword.span.start
  rel : full.NodeRel (specSource src) t head.ident ident head.ident.span.stop.val
  lo : head.start.val ≤ head.ident.span.stop.val
  mark : head.mark = t.log.live
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ (keyword :: first.tokens)

abbrev calls (src : Slice U8) (head : Head) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) head.q.depth.val

abbrev answer (head : Head) (ctx : Initial.Context) (keyword : Token) (ident : Full.Node)
    (first : Initial.Derivation) :=
  Full.inferFinish ctx head.q.pos.val keyword ident head.ident.span.stop.val first

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {keyword : Token} {ident : Full.Node} {first : Initial.Derivation}

theorem Ready.rewind (h : Ready src s t head ctx keyword ident first) (more : full.Extends t u) :
    trace.Trace.rewind u.log head.mark ⦃ log =>
      Ready src s {u with log} head ctx keyword ident first ⦄ := by
  rw [h.mark]
  apply WP.spec_mono (trace.Trace.rollback h.ext.2.1 more.2.1 more.2.2.2)
  rintro log ⟨valid, live, tokens⟩
  have grow : full.Extends t {u with log} := ⟨more.1, valid, more.2.2.1, by simp [tokens]⟩
  exact ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.width,
    h.children, h.saved, h.ext.trans grow, h.start, h.rel.grow grow, h.lo,
    h.mark.trans live.symm, by simp [tokens, h.tokens]⟩

private theorem published_parameter {id : Option full.NodeId} {bound : Option Full.Node}
    {stop : Usize} (h : Ready src s t head ctx keyword ident first) (more : full.Extends t u)
    (resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val) id = some bound)
    (lo : head.ident.span.stop.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length) :
    publish u ⟨⟨head.ident.span.start, stop⟩, head.q.context,
      .TypeParameter none head.ident.id id none none⟩ ⦃ k out =>
      Published (specSource src) u (Full.Node.typeParam ctx none ident
        (bound.map Sum.inl) none stop.val) stop.val k out ⦄ := by
  have start := h.rel.2.2.bounds.1
  rw [h.rel.2.1] at start
  rw [h.context]
  refine type_parameter.publish_fields_spec (bound := bound.map Sum.inl) more.2.1 h.width
    rfl (h.rel.2.2.grow more.2.2.1) ?_ rfl ?_ (congrArg Span.start h.rel.2.1) (start.trans lo) hi
  · cases bound <;> exact resolved
  · cases bound <;> rfl

theorem Ready.emit_spec (h : Ready src s t head ctx keyword ident first)
    (id : Option full.NodeId) (bound : Option Full.Node) (stop : Usize) (last : Initial.Derivation)
    (more : full.Extends t u)
    (resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val) id = some bound)
    (lo : head.ident.span.stop.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    emit u head id stop ⦃ k out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (answer head ctx keyword ident first (.hit bound stop.val last))) k out ⦄ := by
  rw [emit]
  apply WP.spec_bind (published_parameter h more resolved lo hi)
  rintro ⟨k, v⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨param, rfl, _, _, built⟩)⟩
  · erw [WP.spec_ok]
    exact Delivers.done ⟨(h.ext.trans more).trans grow, Or.inl size⟩
  let node : full.Node := ⟨⟨head.start, stop⟩, head.q.context, .InferType param.id⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) v.nodes.val) node =
      some (Full.Node.infer ctx keyword.span.start ident bound stop.val) := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ (specSource src).length := ⟨h.lo.trans lo, hi⟩
    unfold full.Means at built
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, h.context, built, Full.Node.infer, specSpan, h.start]
    cases bound <;> rfl
  have hs : (Full.Node.infer ctx keyword.span.start ident bound stop.val).span = specSpan node.span := by
    change (⟨keyword.span.start, stop.val⟩ : Span) = ⟨head.start.val, stop.val⟩
    rw [h.start]
  apply WP.spec_mono (publish_spec grow.2.1 h.width hd hs)
  rintro ⟨next, out⟩ ⟨ext, log, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨((h.ext.trans more).trans grow).trans ext, Or.inl size⟩
  apply Delivers.done
  refine ⟨((h.ext.trans more).trans grow).trans ext, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
  change out.log.tokens.map specToken =
    s.log.tokens.map specToken ++ (keyword :: (first.tokens ++ last.tokens))
  simp [log, same, tokens, h.tokens]

theorem Ready.bare_spec (h : Ready src s t head ctx keyword ident first) :
    bare t head ⦃ k u => Delivers src (head.q.depth.val + 1) (nodePost src s
      (answer head ctx keyword ident first (.hit none head.ident.span.stop.val {}))) k u ⦄ := by
  have hi := h.rel.2.2.bounds.2
  rw [h.rel.2.1] at hi
  exact h.emit_spec none none _ {} (.refl h.ext.2.1) rfl (Nat.le_refl _) hi (by simp)

end seedbed_typescript.parser.driver.infer
