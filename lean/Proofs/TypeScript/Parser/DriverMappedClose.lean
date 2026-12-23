import Proofs.TypeScript.Parser.DriverMappedReady
import Proofs.TypeScript.Parser.FullItems
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_body

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : mapped.Opening} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {ro : Option Full.Node}
  {key : Key} {param : Full.Node} {«name» markerValue ty : Option Full.Node}
  {body : Body} {tail : Tail}

abbrev fields (tail : Tail) (ro : Option Full.Node) (param : Full.Node)
    («name» markerValue ty : Option Full.Node) : Full.MappedFields :=
  ⟨tail.body.key.lead.left.start.val, ro, param, «name», markerValue, ty⟩

structure Resolved (src : Slice U8) (t : full.Parser) (tail : Tail) (param : Full.Node)
    («name» markerValue ty : Option Full.Node) : Prop where
  parameter : full.Means (specSource src) t tail.body.key.parameter param
  remap : Slot src t tail.body.name «name»
  question : Slot src t tail.body.question markerValue
  result : Slot src t tail.ty ty

theorem Resolved.grow (f : Resolved src t tail param «name» markerValue ty) (more : full.Extends t u) :
    Resolved src u tail param «name» markerValue ty :=
  ⟨f.parameter.grow more.2.2.1, f.remap.grow more, f.question.grow more, f.result.grow more⟩

theorem close_spec {items : full.Items} {ms : Initial.Items Full.Node}
    (a : Ready src s t tail.body.key.lead ctx items.span.stop first ro)
    (f : Resolved src t tail param «name» markerValue ty)
    (rel : full.ItemsRel (specSource src) t items ms items.span.stop.val) :
    close src t tail items ⦃ next u => Goal src s tail.body.key.lead first
      ((input src tail.body.key.lead ctx).close (fields tail ro param «name» markerValue ty)
        ms items.span.stop.val) next u ⦄ := by
  have probe : tail.body.key.lead.q.context.type_probe = ctx.flags.typeProbe := by
    rw [a.context]
    rfl
  simp only [close, Full.MappedInput.close, input, probe]
  apply WP.spec_bind (type_close.read_spec src t items.span.stop .RightBrace ctx
    a.mode a.ext.2.1 a.hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightBrace = .rightBrace by rfl] at post
  have grow := a.ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨right, q, last, hit, ⟨endEq, rfl, le, bound⟩, seen⟩ := post
    have slots := f.grow more
    have readonly := a.modifier.grow more
    have params := slots.parameter
    have nm := slots.remap
    have question := slots.question
    have annotation := slots.result
    have members := rel.grow more.2.2.1
    unfold Slot at readonly nm question annotation
    unfold full.Means at params
    let node : full.Node := ⟨⟨tail.body.key.lead.left.start, stop⟩, tail.body.key.lead.q.context,
      .MappedType tail.body.key.lead.readonly tail.body.key.parameter tail.body.name
        tail.body.question tail.ty items⟩
    let v := Full.Node.mapped ctx (specSpan node.span) ro param «name» markerValue ty ms
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        node = some v := by
      have limits : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length := ⟨a.lo.trans le, bound⟩
      rw [full.decodeNode, ite_eq_left limits]
      simp only [node, full.resolveMappedType, readonly, params, nm, question, annotation,
        members.2, a.context]
      rfl
    rw [hit, goal_hit]
    simp only [endEq]
    apply WP.spec_mono (driver.publish_spec (s := u) more.2.1 a.wide hd rfl)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨p, rfl, built⟩, ?_⟩
    simp [same, seen, a.tokens, Initial.Derivation.append]

end seedbed_typescript.parser.driver.mapped_body
