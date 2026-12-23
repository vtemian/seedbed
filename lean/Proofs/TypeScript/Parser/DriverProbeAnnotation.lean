import Proofs.TypeScript.Parser.DriverProbeSeparator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {tr : Initial.Derivation}

theorem Loop.initializer_spec (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterAfterInit (specSource src) ctx pos.val
        (runAt src head .initializer ctx pos.val))) :
    (do let k ← initializer head pos; ok (k, t)) ⦃ k u => Goal src head post k u ⦄ := by
  simp only [initializer, child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (l.children t ⟨pos, head.depth, head.context⟩ (.Node .Initializer) ctx rfl (l.mode ext) l.hc ext.2.1)
  intro r u result
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (runAt src head .initializer ctx pos.val) at result
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  unfold Full.probeParameterAfterInit at eq
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume]
      exact l.onPending grow (by rw [eq, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume, WP.spec_ok]
      case Miss =>
        rw [reply.2] at eq
        simp only [Initial.optReply, Full.probePrepend_empty] at eq
        exact l.separator_spec grow (tr := tr)
          (by unfold groups.recorded; rw [reply.1]; exact ht) pos eq
      all_goals refine l.onError grow (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [eq, reply]; rfl
  | Ok value =>
    obtain ⟨v, _, last, hit, ⟨item, rfl, rfl, _, _⟩, tokens⟩ := reply
    rw [hit] at eq
    simp only [Initial.optReply, Full.prependReply_append] at eq
    simp only [driver.resume, resume]
    exact l.separator_spec grow (groups.recorded_append (rest := last) ht tokens) item.span.stop eq

theorem Loop.annotation_spec (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterAnnotation (specSource src) (runAt src head) ctx pos.val)) :
    (do let k ← annotation head pos; ok (k, t)) ⦃ k u => Goal src head post k u ⦄ := by
  simp only [annotation, child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (l.children t ⟨pos, head.depth, head.context⟩ (.Node .Annotation) ctx rfl (l.mode ext) l.hc ext.2.1)
  intro r u result
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (runAt src head .annotation ctx pos.val) at result
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  unfold Full.probeParameterAnnotation Full.probeParameterAfterType at eq
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume]
      exact l.onPending grow (by rw [eq, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume, WP.spec_ok]
      case Miss =>
        rw [reply.2] at eq
        simp only [Initial.optReply, Full.probePrepend_empty] at eq
        exact l.initializer_spec grow (tr := tr)
          (by unfold groups.recorded; rw [reply.1]; exact ht) pos eq
      all_goals refine l.onError grow (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [eq, reply]; rfl
  | Ok value =>
    obtain ⟨v, _, last, hit, ⟨item, rfl, rfl, _, _⟩, tokens⟩ := reply
    rw [hit] at eq
    simp only [Initial.optReply, Full.prependReply_append] at eq
    simp only [driver.resume, resume]
    exact l.initializer_spec grow (groups.recorded_append (rest := last) ht tokens) item.span.stop eq

end seedbed_typescript.parser.driver.parameter_probe
