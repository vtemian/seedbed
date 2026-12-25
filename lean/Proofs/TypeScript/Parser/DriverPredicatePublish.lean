import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverPredicateSubject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_predicate

open Spec.TypeScript

structure Ready (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (a : Full.PredicateHead) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.seed.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.seed.q.depth.val
  saved : head.seed.saved = s.log.live
  ext : full.Extends s t
  rel : full.NodeRel src.spec t head.subject a.subject head.subject.span.stop.val
  modifier : full.resolveOptional (full.decode src.spec t.nodes.val)
    (head.seed.modifier.map (·.id)) = some (a.mod ctx)
  shape : head.seed.modifier.isSome = a.modifier.isSome
  left : ((a.mod ctx).getD a.subject).span.start =
    (head.seed.modifier.getD head.subject).span.start.val
  lo : (head.seed.modifier.getD head.subject).span.start.val ≤ head.subject.span.stop.val
  before : head.seed.q.pos.val ≤ head.subject.span.stop.val
  tokens : trace.view t.log.entries =
    trace.view s.log.entries ++ (Full.HintReport.bare (a.modifier.toList) ++ a.first.observed)

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {a : Full.PredicateHead}

theorem miss_spec [src.Fresh] {d pos : Nat} (h : s.log.Valid) (ext : full.Extends s t) :
    miss t s.log.live ⦃ next out =>
      Delivers src d (cursorPost src pos s (.fail .miss)) next out ⦄ := by
  unfold miss
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  exact Delivers.done ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

private def resultNode (head : Head) (ty : Option full.Parsed) : full.Node :=
  ⟨⟨(head.seed.modifier.getD head.subject).span.start, (ty.getD head.subject).span.stop⟩,
    head.seed.q.context, .TypePredicate (head.seed.modifier.map (·.id)) head.subject.id
      (ty.map (·.id))⟩

private theorem finish_eq (t : full.Parser) (head : Head) (ty : Option full.Parsed) :
    finish t head ty = publish t (resultNode head ty) := by
  cases hm : head.seed.modifier <;> cases ty <;>
    simp only [finish, resultNode, hm, Std.bind_ok] <;> rfl

theorem Ready.finish_spec [src.Fresh] (h : Ready src s t head ctx a) (more : full.Extends t u)
    (ty : Option full.Parsed) (v : Option Full.Node)
    (right : (v.getD a.subject).span.stop = (ty.getD head.subject).span.stop.val)
    (resolved : full.resolveOptional (full.decode src.spec u.nodes.val)
      (ty.map (·.id)) = some v)
    (order : head.subject.span.stop.val ≤ (ty.getD head.subject).span.stop.val)
    (hi : (ty.getD head.subject).span.stop.val ≤ src.spec.bytes.length) :
    finish u head ty ⦃ next out => Published src.spec u
      (Full.Node.predicate ctx (a.mod ctx) a.subject v)
      (ty.getD head.subject).span.stop.val next out ⦄ := by
  let node := resultNode head ty
  have limits : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ src.spec.bytes.length := ⟨h.lo.trans order, hi⟩
  have hm := arrow.optional_grow h.modifier more.2.2.1
  have subjectRel := h.rel.2.2.grow more.2.2.1
  unfold full.Means at subjectRel
  rw [finish_eq]
  refine publish_spec (n := node) more.2.1 h.wide ?_ ?_
  · rw [full.decodeNode, ite_eq_left limits]
    simp only [node, resultNode, hm, subjectRel, resolved, h.context, Full.Node.predicate, h.left, right]
    rfl
  · rw [Full.Node.predicate, h.left, right]
    rfl

theorem Ready.bare_spec [src.Fresh] (h : Ready src s t head ctx a) :
    (if a.modifier.isSome then finish t head none else miss t head.seed.saved)
      ⦃ next out => Delivers src (head.seed.q.depth.val + 1)
        (cursorPost src head.seed.q.pos.val s (Full.predicateBare ctx head.seed.q.pos.val head.subject.span.stop.val a))
        next out ⦄ := by
  rw [Full.predicateBare, h.saved]
  cases hm : a.modifier with
  | none => exact miss_spec h.valid h.ext
  | some kw =>
    have span := h.rel.2.1
    have hi := h.rel.2.2.bounds.2
    rw [span] at hi
    apply WP.spec_mono (h.finish_spec (.refl h.ext.2.1) none none
      (congrArg Span.stop span) rfl (Nat.le_refl _) hi)
    rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
    · exact Delivers.done ⟨h.ext.trans grow, Or.inl size⟩
    apply Delivers.done
    refine ⟨h.ext.trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, built⟩, ?_⟩
    simp [same, h.tokens, Full.PredicateHead.prefix, hm]

end seedbed_typescript.parser.driver.type_predicate
