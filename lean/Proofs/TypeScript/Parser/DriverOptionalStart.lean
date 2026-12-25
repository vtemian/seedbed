import Proofs.TypeScript.Parser.DriverOptionalAngle
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional

open Spec.TypeScript

namespace Plan

variable {p : Plan} {t : full.Parser} {post : Post}

theorem Ready.tag (h : p.Ready t)
    (go : p.Handles (Full.optionalTag p.source p.ctx p.read p.pos p.site) post) :
    p.send post (.Call (.Node .TaggedTemplate) p.q (.Optional p.work .Tag)) t := by
  apply Delivers.call (Nat.lt_succ_self _) (p.ask h.ext (.Node .TaggedTemplate) p.q.pos p.context)
  intro r u child
  change dispatch.StagePost (dispatch.NodeValue p.source) t r u
    (p.read .tagged_template p.ctx p.pos) at child
  obtain ⟨more, result⟩ := child
  have grow := h.ext.trans more
  unfold Full.optionalTag Full.optionalChild at go
  simp only [driver.resume, resume]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [result.2] at go
      exact go.pending grow rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2] at go
        simp only [optional.angle, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
        exact (h.move more result.1).angle go
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals rw [result] at go; exact go.reject grow (by intro bad; cases bad) rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, seen⟩ := result
    simp only [hit, Full.optionalMap, Initial.markReply, Initial.choiceReply] at go
    exact go.hit grow (Option.map_eq_some_iff.mpr ⟨_, means, rfl⟩) (by
      rw [seen, h.same, Initial.Derivation.observed_clear _ _ _ _ _ _
        (by cases p.site <;> decide) (by cases p.site <;> decide)]) rfl

theorem Ready.call (h : p.Ready t)
    (which : p.site ≠ .tagged)
    (go : p.Handles (Full.optionalAction p.source p.ctx p.read p.pos p.site) post) :
    p.send post (.Call (.Delimited .Arguments) p.q (.Optional p.work .Call)) t := by
  let rest := if p.site = .first then Full.optionalElement p.source p.ctx p.read p.pos
    else Full.optionalTyped p.source p.ctx p.read p.pos p.site
  have answer : Full.optionalAction p.source p.ctx p.read p.pos p.site =
      Full.optionalCall p.ctx p.read p.pos p.site rest := by
    unfold rest
    cases eq : p.site <;> first | rfl | exact False.elim (which eq)
  rw [answer, Full.optionalCall, Full.optionalChild] at go
  apply Delivers.call (Nat.lt_succ_self _) (p.ask h.ext (.Delimited .Arguments) p.q.pos p.context)
  intro r u child
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
    (p.read .arguments p.ctx p.pos) at child
  obtain ⟨more, result⟩ := child
  have grow := h.ext.trans more
  simp only [driver.resume, resume]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [result.2] at go
      exact go.pending grow rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2] at go
        have ready := h.move more result.1
        simp only
        apply WP.spec_bind p.phase_first_eq
        rintro _ rfl
        change (if decide (p.site = .first) = true then _ else _) ⦃ k u => p.send post k u ⦄
        simp only [decide_eq_true_eq]
        cases eq : p.site with
        | first =>
          simp only [optional.element, Std.bind_ok, WP.spec_ok, ↓reduceIte]
          apply ready.element (rest := Full.optionalTag p.source p.ctx p.read p.pos .first)
          · simp only [rest, eq, ↓reduceIte] at go ⊢
            exact go
          intro v hv retry
          simp only [eq, ↓reduceIte, optional.tag, Std.bind_ok, WP.spec_ok]
          exact hv.tag (by rw [eq]; exact retry)
        | member =>
          simp only [reduceCtorEq, ↓reduceIte, optional.angle, trace.Trace.checkpoint,
            Std.bind_ok, WP.spec_ok]
          apply ready.angle
          simp only [rest, eq, reduceCtorEq, ↓reduceIte] at go ⊢
          exact go
        | tagged => exact False.elim (which eq)
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals rw [result] at go; exact go.reject grow (by intro bad; cases bad) rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨span, ids, rfl, rel⟩, seen⟩ := result
    simp only [hit, rel.cursor, Full.optionalMap, Initial.markReply, Initial.choiceReply] at go
    exact go.hit grow (Option.map_eq_some_iff.mpr ⟨_, rel.inner.2, rfl⟩)
      (by rw [seen, h.same, Initial.Derivation.observed_clear _ _ _ _ _ _
        (by cases p.site <;> decide) (by cases p.site <;> decide)]) rfl

end Plan

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.AccessValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .optional_suffix ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_optional_suffix _ rfl]
  let p : Plan := ⟨src, ⟨q, s.log.live, .First⟩, ctx, s, hm, hc, h, h32, ih⟩
  have ready : p.Ready s := ⟨.refl h, rfl⟩
  simp only [start, call, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply ready.call (by intro bad; cases bad)
  constructor
  · intro t a v stop tr ext rel tokens hit
    simp only [p, chain.accept, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, v, stop.val, tr, hit, ⟨⟨a, stop⟩, rfl, rfl, rel⟩, tokens⟩
  · intro t ht miss
    simp only [p, chain.miss, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ht.ext, ht.same, miss⟩
  · intro t target ext eq
    exact pending_post h ext eq
  · intro t e ext _ err
    exact ⟨ext, err⟩

end seedbed_typescript.parser.driver.optional
