import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverParameterWrap
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript
open binding_element (OptionalNode)

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots marker ty : Option Full.Node}
  {head : Head} {binding : Full.Node} {p : Option full.Parsed}

theorem default_spec (first : Initial.Derivation) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src head.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) s t ctx mods dots binding marker)
    (hp : OptionalNode (specSource src) t p ty)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (head.q.depth.val + 1) (result src s mods first
      (Full.parameterInitReply ctx dots binding marker ty head.q.pos.val
        (read src head.q.depth.val .initializer ctx head.q.pos.val)))
      (.Call (.Node .Initializer) head.q (.Parameters (.ParameterDefault head p))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := head.q) .Initializer rfl hm valid.context ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.q.pos.val) t r u
    (read src head.q.depth.val .initializer ctx head.q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_parameter, finish, valid.front.1]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_parameter, finish]
      case Miss =>
        rw [reply.2]
        exact wrap_spec (first := first) (last := {}) (init := none) (stop := head.q.pos)
          h32 grow (valid.grow more) (hp.grow more) OptionalNode.none (Nat.le_refl _) valid.hi
          (by simp [reply.1, ht])
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, hv, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .initializer) rfl valid.hi hit
    obtain ⟨i, unpack, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit progress
    let last := { tr with marks :=
      ⟨.parameter, "default", head.q.pos.val, i.stop.val⟩ :: tr.marks }
    rw [hit]
    simp only [resume, resume_parameter, finish, unpack, Std.bind_ok]
    exact wrap_spec (first := first) (last := last) (stop := i.stop)
      h32 grow (valid.grow more) (hp.grow more)
      (OptionalNode.some rel.node_rel)
      progress.1.le progress.2 (by rw [tokens, ht])

theorem annotation_spec (first : Initial.Derivation) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src head.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) s t ctx mods dots binding marker)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (head.q.depth.val + 1) (result src s mods first
      (Full.parameterTypeReply (read src head.q.depth.val) ctx dots binding marker head.q.pos.val
        (read src head.q.depth.val .annotation ctx head.q.pos.val)))
      (.Call (.Node .Annotation) head.q (.Parameters (.ParameterAnnotation head))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := head.q) .Annotation rfl hm valid.context ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.q.pos.val) t r u
    (read src head.q.depth.val .annotation ctx head.q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_parameter, after_annotation, valid.front.1]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_parameter, after_annotation, WP.spec_ok]
      case Miss =>
        simp only [reply.2, Full.parameterTypeReply, Initial.markReply, Initial.optReply,
          result_prepend]
        exact default_spec (first.append {}) h h32 ih mode grow (valid.grow more)
          OptionalNode.none (by simp [reply.1, ht, Initial.Derivation.append])
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, hv, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .annotation) rfl valid.hi hit
    obtain ⟨item, unpack, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit progress
    let last := { tr with marks :=
      ⟨.parameter, "annotation", head.q.pos.val, item.stop.val⟩ :: tr.marks }
    simp only [resume, resume_parameter, after_annotation, unpack, Std.bind_ok, WP.spec_ok, hit, Full.parameterTypeReply,
      Initial.markReply, Initial.optReply, result_prepend]
    exact default_spec (head := { head with q := { head.q with pos := item.stop } })
      (first.append last) h h32 ih mode grow
      (valid.advance more (stop := item.stop) progress.1.le progress.2)
      (OptionalNode.some rel.node_rel)
      (by simp [tokens, ht, last, Initial.Derivation.append])

end seedbed_typescript.parser.driver.parameter_binding
