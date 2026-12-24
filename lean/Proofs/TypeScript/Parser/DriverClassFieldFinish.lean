import Proofs.TypeScript.Parser.DriverClassFieldIssue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_field

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {id : Full.Node} {bang ty : Option Full.Node} {first : Initial.Derivation}

abbrev Head.questionNode (head : Head) (ctx : Initial.Context) :=
  full.objectQuestion (full.project ctx) head.question

private def output (head : Head) (init : Option full.NodeId) (stop : Usize) : full.Node :=
  ⟨⟨head.binding.span.start, stop⟩, head.q.context,
    .PropertyDeclaration head.binding.id head.question head.bang head.ty init⟩

private theorem Ready.emit (h : Ready src s t head ctx id bang ty first)
    {i : Option full.NodeId} {v : Option Full.Node} (hi : Opt src t i v) :
    finish src t head i ⦃ k u =>
      Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
        (Full.fieldFinish (specSource src) ctx head.q.depth.val id
          (head.questionNode ctx) bang ty v head.q.pos.val))) k u ⦄ := by
  rw [finish, Full.fieldFinish]
  apply WP.spec_bind (scanner.scan_correct src head.q.pos .Normal t.mode)
  intro x hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases x with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    apply WP.spec_bind (h.issue_spec hi x)
    intro issue eq
    simp only [specScan, ← eq]
    cases issue with
    | some pos =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    | none =>
      apply WP.spec_bind (jump.checked_stop_spec src t head.q ctx h.mode h.context h.ext.2.1 h.hi)
      rintro ⟨r, out⟩ ⟨more, post⟩
      have grow := h.ext.trans more
      cases r with
      | Err e =>
        cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
        case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
        case TooLarge => exact ⟨grow, post⟩
        all_goals exact ⟨grow, by rw [post]; rfl⟩
      | Ok ending =>
        obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
        let node := output head i ending
        let value := Full.classFieldValue ctx id (head.questionNode ctx) bang ty v ending.val
        have span : value.span = specSpan node.span := by
          simp only [value, Full.classFieldValue, Full.Node.inContext, Full.Node.span, h.binding.2.1]
          rfl
        have decode : full.decodeNode (specSource src) (full.decode (specSource src) out.nodes.val)
            node = some value := by
          have ident := (h.binding.grow more).2.2
          unfold full.Means at ident
          have mark := arrow.optional_grow h.marker more.2.2.1
          have annotation := arrow.optional_grow h.annotation more.2.2.1
          have init := arrow.optional_grow hi more.2.2.1
          rw [full.decodeNode, ite_eq_left ⟨h.lo.trans limits.1, limits.2⟩]
          simp only [node, output, h.context, full.resolveClassField, ident, mark,
            annotation, init, value, Full.classFieldValue, h.binding.2.1]
          rfl
        apply WP.spec_mono (publish_spec grow.2.1 h.width decode span)
        rintro ⟨k, u⟩ ⟨extra, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
        · exact Delivers.done ⟨grow.trans extra, Or.inl size⟩
        apply Delivers.done
        exact ⟨grow.trans extra, value, ending.val, first.append (tr.append {}),
          by rw [hit]; rfl, ⟨p, rfl, rel⟩,
          by simp [same, seen, h.tokens, Initial.Derivation.append]⟩

theorem Ready.init_spec (h : Ready src s t head ctx id bang ty first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Full.fieldInit (specSource src) ctx head.q.depth.val (read src head) id
        (head.questionNode ctx) bang ty head.q.pos.val)))
      (request head .Initializer) t := by
  apply h.field_spec .Initializer
    (Full.fieldFinish (specSource src) ctx head.q.depth.val id (head.questionNode ctx) bang ty)
  intro u stop i v trace ready resolved
  rw [advance]
  exact ready.emit resolved

theorem Ready.type_spec (h : Ready src s t head ctx id bang none first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Full.fieldType (specSource src) ctx head.q.depth.val (read src head) id (head.questionNode ctx) bang head.q.pos.val)))
      (request head .Annotation) t := by
  apply h.field_spec .Annotation (Full.fieldInit (specSource src) ctx head.q.depth.val (read src head) id (head.questionNode ctx) bang)
  intro u stop i v trace ready resolved
  let updated := { moved head stop with ty := i }
  have typed : Ready src s u updated ctx id bang v trace :=
    ⟨ready.mode, ready.context, ready.log, ready.width, ready.children, ready.saved, ready.ext,
      ready.binding, ready.marker, resolved, ready.lo, ready.hi, ready.tokens⟩
  simp only [advance, field_eq, Std.bind_ok, WP.spec_ok]
  exact typed.init_spec

theorem Ready.bang_spec (h : Ready src s t head ctx id none none first) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Initial.bindReply (Initial.optReply head.q.pos.val
        (read src head .definite_assignment ctx head.q.pos.val))
        (Full.fieldType (specSource src) ctx head.q.depth.val (read src head) id (head.questionNode ctx))))) (request head .Bang) t := by
  apply h.field_spec .Bang (Full.fieldType (specSource src) ctx head.q.depth.val (read src head) id (head.questionNode ctx))
  intro u stop i v trace ready resolved
  let updated := { moved head stop with bang := i }
  have marked : Ready src s u updated ctx id v none trace :=
    ⟨ready.mode, ready.context, ready.log, ready.width, ready.children, ready.saved, ready.ext,
      ready.binding, resolved, ready.annotation, ready.lo, ready.hi, ready.tokens⟩
  simp only [advance, field_eq, Std.bind_ok, WP.spec_ok]
  exact marked.type_spec

end seedbed_typescript.parser.driver.class_field
