import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverProbeSeparator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {tr : Initial.Derivation}

theorem Loop.initializer_spec [src.Fresh] (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterAfterInit src.spec ctx pos.val
        (runAt src head .initializer ctx pos.val))) :
    (do let k ← initializer head pos; ok (k, t)) ⦃ k u => Goal src head post k u ⦄ := by
  simp only [initializer, child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (l.children.cursorNode (q := ⟨pos, head.depth, head.context⟩) .Initializer rfl
      (l.mode ext) l.hc ext.2.1)
  intro r u result
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (runAt src head .initializer ctx pos.val) at result
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  unfold Full.probeParameterAfterInit at eq
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_parameter, resume]
      exact l.onPending grow (by rw [eq, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_parameter, resume, WP.spec_ok]
      case Miss =>
        rw [reply.2] at eq
        simp only [Initial.optReply, Full.probePrepend_empty] at eq
        exact l.separator_spec grow (tr := tr)
          (by unfold groups.recorded; rw [reply.1]; exact ht) pos eq
      all_goals refine l.onError grow (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [eq, reply]; rfl
  | Ok value =>
    obtain ⟨v, _, last, hit, hv, tokens⟩ := reply
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec hv (Full.Read.run_hit_le hit)
    rw [valid.end_eq] at hit
    rw [hit] at eq
    simp only [Initial.optReply, Full.prependReply_append] at eq
    simp only [driver.resume, resume_parameter, resume, unpack, Std.bind_ok]
    exact l.separator_spec grow (groups.recorded_append (rest := last) ht tokens) item.stop eq

theorem Loop.annotation_spec [src.Fresh] (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterAnnotation src.spec (runAt src head) ctx pos.val)) :
    (do let k ← annotation head pos; ok (k, t)) ⦃ k u => Goal src head post k u ⦄ := by
  simp only [annotation, child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (l.children.cursorNode (q := ⟨pos, head.depth, head.context⟩) .Annotation rfl
      (l.mode ext) l.hc ext.2.1)
  intro r u result
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (runAt src head .annotation ctx pos.val) at result
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  unfold Full.probeParameterAnnotation Full.probeParameterAfterType at eq
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_parameter, resume]
      exact l.onPending grow (by rw [eq, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_parameter, resume, WP.spec_ok]
      case Miss =>
        rw [reply.2] at eq
        simp only [Initial.optReply, Full.probePrepend_empty] at eq
        exact l.initializer_spec grow (tr := tr)
          (by unfold groups.recorded; rw [reply.1]; exact ht) pos eq
      all_goals refine l.onError grow (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [eq, reply]; rfl
  | Ok value =>
    obtain ⟨v, _, last, hit, hv, tokens⟩ := reply
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec hv (Full.Read.run_hit_le hit)
    rw [valid.end_eq] at hit
    rw [hit] at eq
    simp only [Initial.optReply, Full.prependReply_append] at eq
    simp only [driver.resume, resume_parameter, resume, unpack, Std.bind_ok]
    exact l.initializer_spec grow (groups.recorded_append (rest := last) ht tokens) item.stop eq

end seedbed_typescript.parser.driver.parameter_probe
