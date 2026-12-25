import Proofs.TypeScript.Parser.DriverParameterFront
import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ClassElementBare
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_element

open Spec.TypeScript

structure Plan where
  src : reader.Input
  [fresh : src.Fresh]
  s : full.Parser
  q : full.Request
  front : parameter.Front
  ctx : Initial.Context
  mods : Option (Initial.Items Full.Node)
  first : Initial.Derivation
  mode : ctx.mode = specMode s.mode
  context : q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src q.depth.val
  inside : ctx.flags.classMember.isSome = true
  kinds : ∀ ms, mods = some ms → Full.modifierKinds ms.values = true
  declared : ∀ ms, mods = some ms → ctx.flags.classMember.any (·.declared) =
    ms.values.any (fun n => n.kind == .declareKeyword)

attribute [instance] Plan.fresh

namespace Plan

abbrev source (p : Plan) := p.src.spec
abbrev read (p : Plan) := Full.Read.run (Full.incremental Full.driverRules) p.source p.q.depth.val
abbrev send (p : Plan) (a : Initial.Reply Full.Node) := Delivers p.src (p.q.depth.val + 1)
  (nodePost p.src p.s (Initial.prependReply p.first (Full.modifiedClassElement p.mods a)))

structure Ready (p : Plan) (t : full.Parser) : Prop where
  ext : full.Extends p.s t
  front : p.front.Valid p.source p.s t p.mods p.q.pos.val
  tokens : trace.view t.log.entries = trace.view p.s.log.entries ++ p.first.observed

variable {p : Plan} {t u : full.Parser} {item : full.Parsed} {v : Full.Node}

theorem Ready.move (h : p.Ready t) (more : full.Extends t u) (same : u.log.entries = t.log.entries) :
    p.Ready u := ⟨h.ext.trans more, h.front.grow more.2.2.1, by rw [same, h.tokens]⟩

private theorem modified_span {ms : Initial.Items Full.Node} {pos : Nat}
    (bare : Full.bareClassElement v = true) (first : ms.values.head?.map (·.span.start) = some pos)
    (span : v.span = specSpan item.span) :
    (Full.applyClassModifiers ms v).span = ⟨pos, item.span.stop.val⟩ := by
  rw [Full.bareClassElement_span bare, Full.modifiedSpan, first, span]
  rfl


theorem wrap_spec (p : Plan) (child : full.Request) (ctx : Initial.Context)
    (context : child.context = full.project ctx) (ext : full.Extends p.s t)
    (front : p.front.Valid p.source p.s t p.mods p.q.pos.val)
    (rel : full.NodeRel p.source t item v item.span.stop.val)
    (bare : Full.ClassResult ctx v)
    (member : ctx.flags.classMember = p.ctx.flags.classMember)
    (advance : p.q.pos.val ≤ item.span.stop.val)
    (last : Initial.Derivation) (seen : trace.view t.log.entries =
      trace.view p.s.log.entries ++ (p.first.append last).observed) :
    wrap t child p.front item ⦃ k u => p.send (.hit v item.span.stop.val last) k u ⦄ := by
  have resolved := front.2.1
  unfold wrap
  cases hm : p.front.mods with
  | none =>
    rw [hm, full.resolveOptionalItems] at resolved
    have empty := Option.some.inj resolved.symm
    rw [WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, v, _, p.first.append last, by rw [empty]; rfl, ⟨item, rfl, rel⟩, seen⟩
  | some items =>
    rw [hm, full.resolveOptionalItems] at resolved
    obtain ⟨ms, ok, eq⟩ := Option.map_eq_some_iff.mp resolved
    obtain ⟨first, lo⟩ := front.2.2 ms eq.symm
    have le := lo.trans advance
    have hi := rel.2.2.bounds.2
    rw [rel.2.1] at hi
    change item.span.stop.val ≤ p.source.bytes.length at hi
    let n : full.Node := ⟨⟨p.front.first, item.span.stop⟩, child.context, .ModifiedClassMember items item.id⟩
    have span : (Full.applyClassModifiers ms v).span = specSpan n.span :=
      modified_span bare.1 first rel.2.1
    have decode : full.decodeNode p.source (full.decode p.source t.nodes.val) n =
        some (Full.applyClassModifiers ms v) := by
      have childOk := rel.2.2
      unfold full.Means at childOk
      rw [full.decodeNode, ite_eq_left (And.intro le hi)]
      change full.resolveModifiedClass p.source _ (specSpan n.span)
        (full.fullFlags child.context) items item.id (child.context.class_member.any (·.declared)) = _
      refine full.resolveModifiedClass_publish ok childOk (p.kinds ms eq.symm) bare.1 ?_ span ?_
      · rw [context, full.fullFlags_project]
        exact bare.2
      · simp only [context, full.project, member, ← p.declared ms eq.symm]
        cases p.ctx.flags.classMember <;> rfl
    apply WP.spec_mono (publish_spec ext.2.1 p.wide decode span)
    rintro ⟨k, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨result, rfl, node⟩)⟩
    · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
    apply Delivers.done
    exact ⟨ext.trans more, Full.applyClassModifiers ms v, _, p.first.append last,
      by rw [← eq]; rfl, ⟨result, rfl, node⟩, by rw [same, seen]⟩

end Plan

end seedbed_typescript.parser.driver.class_element
