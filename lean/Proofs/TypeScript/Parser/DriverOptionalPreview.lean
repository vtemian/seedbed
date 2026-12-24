import Proofs.TypeScript.Parser.DriverOptionalFallback
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional.Plan

open Spec.TypeScript

variable {p : Plan} {t u : full.Parser} {post : Post}

abbrev fallbackReply (p : Plan) := Full.optionalFallback p.source p.ctx p.read p.pos p.site

theorem Ready.restore (h : p.Ready t) (more : full.Extends t u)
    (go : p.Handles p.fallbackReply post) :
    (do let log ← u.log.rewind t.log.live
        fallback p.src { u with log } p.work) ⦃ next out => p.send post next out ⦄ := by
  apply WP.spec_bind (trace.Trace.rollback_entries h.ext.2.1 more.2.1 more.2.2.2)
  rintro log ⟨ok, _, same⟩
  have grow : full.Extends t { u with log } := ⟨more.1, ok, more.2.2.1, by simp [same]⟩
  exact (h.move grow same).fallback_spec go

private def strictReply (p : Plan) : Initial.Reply Full.Access :=
  let why := match p.read .type_arguments p.ctx p.pos with
    | .hit .. => Initial.Failure.miss
    | .fail why => why
  Initial.choiceReply (.fail why) p.fallbackReply

private theorem Ready.strict (h : p.Ready t) (saved : Usize) (eq : saved = t.log.live)
    (go : p.Handles p.strictReply post) :
    p.send post (.Call (.Delimited .TypeArguments) p.q (.Optional p.work (.Strict saved))) t := by
  rw [eq]
  apply Delivers.call (Nat.lt_succ_self _) (p.ask h.ext (.Delimited .TypeArguments) p.q.pos p.context)
  intro r u child
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
    (p.read .type_arguments p.ctx p.pos) at child
  obtain ⟨more, result⟩ := child
  have grow := h.ext.trans more
  unfold strictReply at go
  simp only [driver.resume, resume, after_strict]
  cases r with
  | Ok x =>
    obtain ⟨_, _, _, hit, ⟨_, _, rfl, _⟩, _⟩ := result
    rw [hit] at go
    exact h.restore more go
  | Err err =>
    cases err with
    | Pending target =>
      rw [result.2] at go
      exact go.pending grow rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2] at go
        exact h.restore more go
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals rw [result] at go; exact go.reject grow (by intro bad; cases bad) rfl

private abbrev trial (p : Plan) : full.Request :=
  { p.q with context := { p.q.context with type_probe := true } }

theorem Ready.probe_spec (h : p.Ready t)
    (go : p.Handles (Initial.choiceReply (.fail (Full.optionalDiagnostic p.ctx p.read p.pos))
      p.fallbackReply) post) :
    probe p.src t p.work t.log.live ⦃ next out => p.send post next out ⦄ := by
  have probeFlag : p.work.q.context.type_probe = p.ctx.flags.typeProbe := by rw [p.context]; rfl
  rw [probe, probeFlag]
  unfold Full.optionalDiagnostic at go
  cases flag : p.ctx.flags.typeProbe with
  | true =>
    rw [flag] at go
    exact h.fallback_spec go
  | false =>
    simp only [flag, Bool.false_eq_true, ↓reduceIte] at go
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have projected : p.trial.context = full.project (p.ctx.enter .typeProbe) := by
      rw [show p.trial.context = { p.work.q.context with type_probe := true } by rfl, p.context]
      rfl
    apply Delivers.call (Nat.lt_succ_self _)
      (p.children t p.trial (.Delimited .TypeArgumentsInExpression)
        (p.ctx.enter .typeProbe) rfl (p.mode_at h.ext) projected h.ext.2.1)
    intro r u child
    change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
      (p.read .type_arguments_in_expression (p.ctx.enter .typeProbe) p.pos) at child
    obtain ⟨more, result⟩ := child
    have grow := h.ext.trans more
    simp only [driver.resume, resume, after_probe]
    cases r with
    | Ok value =>
      obtain ⟨_, _, _, hit, ⟨_, _, rfl, _⟩, _⟩ := result
      rw [hit] at go
      apply WP.spec_bind (trace.Trace.rollback_entries h.ext.2.1 more.2.1 more.2.2.2)
      rintro log ⟨ok, live, same⟩
      have ext : full.Extends t { u with log } := ⟨more.1, ok, more.2.2.1, by simp [same]⟩
      rw [WP.spec_ok]
      apply (h.move ext same).strict _ live.symm
      unfold strictReply
      cases eq : p.read .type_arguments p.ctx p.pos <;> rw [eq] at go <;> exact go
    | Err err =>
      cases err with
      | Pending target =>
        rw [result.2] at go
        exact go.pending grow rfl
      | Parse e =>
        cases e
        case TooLarge => exact go.reject grow (by intro bad; cases bad) result
        case Miss =>
          rw [result.2] at go
          exact h.restore more go
        case Exhausted =>
          rw [result] at go
          exact go.reject grow (by intro bad; cases bad) rfl
        all_goals rw [result] at go; exact h.restore more go

end seedbed_typescript.parser.driver.optional.Plan
