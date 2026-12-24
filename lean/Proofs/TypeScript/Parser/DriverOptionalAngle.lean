import Proofs.TypeScript.Parser.DriverOptionalCall
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional.Plan

open Spec.TypeScript

variable {p : Plan} {t u : full.Parser} {post : Post}

def Types.tagAnswer (x : Types p t u) : Initial.Reply Full.Access :=
  let tag := Initial.prependReply x.tr (Full.optionalMap (.genericTagged x.args.items)
    (p.read .tagged_template p.ctx x.pos.val))
  if p.site = .first then Initial.choiceReply
    (Initial.markReply .optional_suffix "generic_tagged" p.pos tag) x.requiredAnswer
  else Initial.markReply .optional_chain "tagged" p.pos tag

private theorem Types.tag_spec (x : Types p t u) (go : p.Handles x.tagAnswer post) :
    p.send post (.Call (.Node .TaggedTemplate) (p.child x.pos)
      (.Optional p.work (.TypedTag ⟨t.log.live, x.ids, x.pos⟩))) u := by
  apply Delivers.call (Nat.lt_succ_self _)
    (p.ask (x.start.ext.trans x.more) (.Node .TaggedTemplate) x.pos p.context)
  intro r v child
  change dispatch.StagePost (dispatch.NodeValue p.source) u r v
    (p.read .tagged_template p.ctx x.pos.val) at child
  obtain ⟨more, result⟩ := child
  have grow := x.start.ext.trans (x.more.trans more)
  unfold tagAnswer at go
  simp only [driver.resume, resume, after_typed_tag]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [result.2] at go
      apply go.pending grow
      split <;> rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2] at go
        simp only
        apply WP.spec_bind p.phase_first_eq
        rintro _ rfl
        change (if decide (p.site = .first) = true then _ else _) ⦃ k u => p.send post k u ⦄
        simp only [decide_eq_true_eq]
        by_cases ph : p.site = .first
        · simp only [ite_eq_left ph] at go ⊢
          apply WP.spec_bind ((x.grow more result.1).required_spec ph go)
          intro next done
          rw [WP.spec_ok]
          exact done
        · simp only [ite_eq_right ph] at go ⊢
          exact go.rewind x.start (x.more.trans more) rfl
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals
        rw [result] at go
        exact go.reject grow (by intro bad; cases bad) (by split <;> rfl)
  | Ok value =>
    obtain ⟨tpl, _, last, hit, ⟨item, rfl, rfl, _, means⟩, seen⟩ := result
    rw [hit] at go
    have access : full.AccessRel p.source v (.Tagged (some x.ids) item.id)
        (.genericTagged x.args.items tpl) := by
      rw [full.AccessRel, full.resolveAccess, x.resolve more]
      exact Option.map_eq_some_iff.mpr ⟨_, means, rfl⟩
    split at go <;>
      simp only [Full.optionalMap, Initial.markReply, Initial.prependReply, Initial.choiceReply]
        at go <;>
      exact go.hit grow access (by simp [seen, x.tokens, x.start.same, Initial.Derivation.append]) rfl

theorem Ready.angle (h : p.Ready t)
    (go : p.Handles (Full.optionalTyped p.source p.ctx p.read p.pos p.site) post) :
    p.send post (.Call (.Delimited .TypeArgumentsInExpression) p.q
      (.Optional p.work (.Angle t.log.live))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (p.ask h.ext (.Delimited .TypeArgumentsInExpression) p.q.pos p.context)
  intro r u child
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
    (p.read .type_arguments_in_expression p.ctx p.pos) at child
  obtain ⟨more, result⟩ := child
  have grow := h.ext.trans more
  simp only [driver.resume, resume, after_angle]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      have failed : Full.optionalAngles p.ctx p.read p.pos =
          .fail (.pending (rule.decode target)) := by rw [Full.optionalAngles, result.2]; rfl
      rw [Full.optionalTyped_fail _ failed] at go
      exact go.pending grow rfl
    | Parse e =>
      cases e
      case Miss =>
        have failed : Full.optionalAngles p.ctx p.read p.pos =
            .fail (Full.optionalDiagnostic p.ctx p.read p.pos) := by
          rw [Full.optionalAngles, result.2]; rfl
        rw [Full.optionalTyped_fail _ failed] at go
        have live : u.log.live = t.log.live := by
          apply UScalar.eq_of_val_eq
          rw [← trace.Trace.entries_length more.2.1, ← trace.Trace.entries_length h.ext.2.1,
            result.1]
        rw [← live]
        exact (h.move more result.1).probe_spec go
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals
        have fail := result
        simp only [full.FailurePost] at fail
        have eq := congrArg (Initial.choiceReply ·
          (.fail (Full.optionalDiagnostic p.ctx p.read p.pos))) fail
        rw [Full.optionalTyped_fail _ (show Full.optionalAngles p.ctx p.read p.pos = _ from eq)] at go
        exact go.reject grow (by intro bad; cases bad) rfl
  | Ok value =>
    obtain ⟨args, _, tr, hit, ⟨span, ids, rfl, rel⟩, seen⟩ := result
    have typed : Full.optionalAngles p.ctx p.read p.pos = .hit args span.stop.val tr := by
      rw [Full.optionalAngles, hit, rel.cursor]
      rfl
    let x : Types p t u := ⟨h, more, ids, args, span.stop, tr, rel.inner.2, seen⟩
    rw [Full.optionalTyped_hit _ typed] at go
    simp only
    apply WP.spec_bind p.phase_member_eq
    rintro _ rfl
    change (if decide (p.site = .member) = true then _ else _) ⦃ k u => p.send post k u ⦄
    simp only [decide_eq_true_eq]
    cases ph : p.site with
    | member =>
      simp only [↓reduceIte, typed_call, Std.bind_ok, WP.spec_ok]
      apply x.call_spec
      simp only [x, Types.callAnswer, fallbackReply, Full.optionalArgs, ph,
        Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at go ⊢
      exact go
    | tagged | first =>
      simp only [reduceCtorEq, ↓reduceIte, WP.spec_ok]
      apply x.tag_spec
      simp only [x, Types.tagAnswer, Types.requiredAnswer, ph,
        reduceCtorEq, ↓reduceIte] at go ⊢
      exact go

end seedbed_typescript.parser.driver.optional.Plan
