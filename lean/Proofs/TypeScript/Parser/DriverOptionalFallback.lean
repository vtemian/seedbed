import Proofs.TypeScript.Parser.DriverOptionalName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional.Plan

open Spec.TypeScript

variable {p : Plan} {t : full.Parser} {post : Post}

private theorem Ready.property (h : p.Ready t) (site : p.site = .member)
    (go : p.Handles (Full.optionalProperty p.source p.ctx p.read p.pos .member) post) :
    optional.property p.src t p.work ⦃ next u => p.send post next u ⦄ := by
  unfold optional.property
  apply WP.spec_bind (reader.scan_doc_spec p.src p.q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← p.mode_at h.ext] at hs
  change specScan item = Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.pos .normal at hs
  rw [Full.optionalProperty, ← hs] at go
  cases item with
  | Err err =>
    simp only [driver.failed, Std.bind_ok, WP.spec_ok]
    exact go.failed h.ext (by intro bad; cases bad) rfl
  | Ok dot =>
    simp only [kind_ne, Std.bind_ok, show specTokenKind .Dot = .dot by rfl,
      show specTokenKind dot.kind = (specToken dot).kind by rfl]
    by_cases hk : (specToken dot).kind = .dot
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte]
      simp only [specScan, ite_eq_right hk] at go
      exact go.miss h rfl
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    simp only [specScan, ite_eq_left hk] at go
    step with trace.Trace.push_entries t.log dot h.ext.2.1 as ⟨r, log, pushed⟩
    rcases pushed with ⟨rfl, rfl, size⟩ | ⟨rfl, valid, _, tokens⟩
    · simp only [driver.failed, Std.bind_ok, WP.spec_ok]
      exact go.failed h.ext (by intro bad; cases bad)
        (Or.inr (size ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1)))
    exact p.name_spec dot.span.stop false (t := {t with log})
      (h.ext.trans (full.Extends.append_log valid tokens)) {tokens := [specToken dot]}
      (by simp [tokens, h.same]) (by rw [site]; exact go)

theorem Ready.element (h : p.Ready t) {rest : Initial.Reply Full.Access}
    (go : p.Handles (Full.optionalChild p.site "element" p.pos .element
      (p.read .element_access p.ctx p.pos) rest) post)
    (retry : ∀ {u}, p.Ready u → p.Handles rest post →
      (if p.site = .first then (do let k ← tag p.work; ok (k, u))
       else optional.property p.src u p.work) ⦃ next out => p.send post next out ⦄) :
    p.send post (.Call (.Node .ElementAccess) p.q (.Optional p.work .Element)) t := by
  apply Delivers.call (Nat.lt_succ_self _) (p.ask h.ext (.Node .ElementAccess) p.q.pos p.context)
  intro r u child
  change dispatch.StagePost (dispatch.AtValue p.source) t r u
    (p.read .element_access p.ctx p.pos) at child
  obtain ⟨more, result⟩ := child
  have grow := h.ext.trans more
  unfold Full.optionalChild at go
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
        have next := retry (h.move more result.1) go
        simp only
        apply WP.spec_bind p.phase_first_eq
        rintro _ rfl
        change (if decide (p.site = .first) = true then _ else _) ⦃ k u => p.send post k u ⦄
        simp only [decide_eq_true_eq]
        exact next
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals rw [result] at go; exact go.reject grow (by intro bad; cases bad) rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, stop, rfl, rfl, _, _, means⟩, tokens⟩ := result
    simp only [hit, Full.optionalMap, Initial.markReply, Initial.choiceReply] at go
    exact go.hit grow (Option.map_eq_some_iff.mpr ⟨_, means, rfl⟩) (by
      rw [tokens, h.same]
      cases p.site <;> rfl) rfl

theorem Ready.fallback_spec (h : p.Ready t)
    (go : p.Handles (Full.optionalFallback p.source p.ctx p.read p.pos p.site) post) :
    fallback p.src t p.work ⦃ next u => p.send post next u ⦄ := by
  have deco : p.work.q.context.decorator = p.ctx.flags.decorator := by rw [p.context]; rfl
  cases ph : p.work.phase with
  | First =>
    have eq : p.site = .first := by rw [site, ph]
    simp only [fallback, ph]
    apply p.name_spec p.q.pos true h.ext {} (by simp [h.same])
    rw [eq] at go ⊢
    simp only [Full.optionalFallback, Full.optionalProperty, pos] at go
    cases hn : Full.optionalName p.source p.ctx p.read p.q.pos true <;>
      simp [Initial.prependReply, Initial.Derivation.append, pos, hn] at go ⊢ <;> exact go
  | Tagged =>
    simp only [fallback, ph]
    exact go.miss h (by rw [site, ph]; rfl)
  | Member =>
    have eq : p.site = .member := by rw [site, ph]
    simp only [eq, Full.optionalFallback, Full.optionalMemberEnd] at go
    simp only [fallback, ph, deco]
    cases hd : p.ctx.flags.decorator with
    | true => rw [hd] at go; exact h.property eq go
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at go
      simp only [Bool.false_eq_true, ↓reduceIte, optional.element, Std.bind_ok, WP.spec_ok]
      apply h.element (rest := Full.optionalProperty p.source p.ctx p.read p.pos .member)
        (by rw [eq]; exact go)
      intro u next retry
      simp only [eq, reduceCtorEq, ↓reduceIte]
      exact next.property eq retry

end seedbed_typescript.parser.driver.optional.Plan
