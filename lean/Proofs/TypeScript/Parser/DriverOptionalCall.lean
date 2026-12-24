import Proofs.TypeScript.Parser.DriverOptionalPreview
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional.Plan

open Spec.TypeScript

structure Types (p : Plan) (t u : full.Parser) where
  start : p.Ready t
  more : full.Extends t u
  ids : full.Items
  args : Full.Delimited
  pos : Usize
  tr : Initial.Derivation
  resolved : full.resolveItems p.source (full.decode p.source u.nodes.val) ids = some args.items
  tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed

namespace Types

variable {p : Plan} {t u : full.Parser} {post : Post}

def callAnswer (x : Types p t u) : Initial.Reply Full.Access :=
  let args := p.read .arguments p.ctx x.pos.val
  let build := fun a : Full.Delimited => Initial.AccessAction.genericCall x.args.items a.items
  if p.site = .first then Initial.markReply .optional_suffix "generic_call" p.pos
    (Initial.prependReply x.tr (Full.optionalMap build (Initial.cutReply x.pos.val args)))
  else Initial.choiceReply (Initial.markReply .optional_chain "call" p.pos
    (Initial.prependReply x.tr (Full.optionalMap build args))) p.fallbackReply

def requiredAnswer (x : Types p t u) : Initial.Reply Full.Access :=
  Initial.markReply .optional_suffix "generic_call" p.pos
    (Initial.prependReply x.tr (Full.optionalMap
      (fun a : Full.Delimited => .genericCall x.args.items a.items)
      (Full.optionalArgs p.source p.ctx p.read x.pos.val true)))

def grow (x : Types p t u) {v : full.Parser}
    (ext : full.Extends u v) (same : v.log.entries = u.log.entries) : Types p t v :=
  ⟨x.start, x.more.trans ext, x.ids, x.args, x.pos, x.tr,
    (full.ItemsRel.grow (s := u) (t := v) (stop := x.ids.span.stop.val) ⟨rfl, x.resolved⟩
      ext.2.2.1).2, by rw [same, x.tokens]⟩

theorem resolve (x : Types p t u) {v : full.Parser} (ext : full.Extends u v) :
    full.resolveItems p.source (full.decode p.source v.nodes.val) x.ids = some x.args.items :=
  (full.ItemsRel.grow (s := u) (t := v) (stop := x.ids.span.stop.val) ⟨rfl, x.resolved⟩ ext.2.2.1).2

theorem call_spec (x : Types p t u) (go : p.Handles x.callAnswer post) :
    p.send post (.Call (.Delimited .Arguments) (p.child x.pos)
      (.Optional p.work (.TypedCall ⟨t.log.live, x.ids, x.pos⟩))) u := by
  apply Delivers.call (Nat.lt_succ_self _)
    (p.ask (x.start.ext.trans x.more) (.Delimited .Arguments) x.pos p.context)
  intro r v child
  change dispatch.StagePost (dispatch.DelimitedValue p.source) u r v
    (p.read .arguments p.ctx x.pos.val) at child
  obtain ⟨more, result⟩ := child
  have grow := x.start.ext.trans (x.more.trans more)
  unfold callAnswer at go
  simp only [driver.resume, resume, after_typed_call]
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
        · simp only [ite_eq_left ph, driver.failed, Std.bind_ok, WP.spec_ok]
          simp only [ite_eq_left ph] at go
          exact go.failed grow (by intro bad; cases bad) rfl
        · simp only [ite_eq_right ph] at go ⊢
          exact x.start.restore (x.more.trans more) go
      case TooLarge => exact go.reject grow (by intro bad; cases bad) result
      all_goals
        rw [result] at go
        exact go.reject grow (by intro bad; cases bad) (by split <;> rfl)
  | Ok value =>
    obtain ⟨args, _, last, hit, ⟨span, ids, rfl, rel⟩, seen⟩ := result
    rw [hit, rel.cursor] at go
    have access : full.AccessRel p.source v (.Call (some x.ids) ids)
        (.genericCall x.args.items args.items) := by
      rw [full.AccessRel, full.resolveAccess, x.resolve more]
      exact Option.map_eq_some_iff.mpr ⟨_, rel.inner.2, rfl⟩
    split at go <;>
      simp only [Initial.cutReply, Full.optionalMap, Initial.markReply, Initial.prependReply,
        Initial.choiceReply] at go <;>
      exact go.hit grow access (by simp [seen, x.tokens, x.start.same, Initial.Derivation.append]) rfl

theorem required_spec (x : Types p t u) (site : p.site = .first)
    (go : p.Handles x.requiredAnswer post) :
    required p.src u p.work ⟨t.log.live, x.ids, x.pos⟩ ⦃ next => p.send post next u ⦄ := by
  have ext := x.start.ext.trans x.more
  unfold required
  apply WP.spec_bind (reader.scan_doc_spec p.src x.pos .Normal u.mode)
  intro item hs
  simp only [specGoal, ← p.mode_at ext] at hs
  rw [requiredAnswer, Full.optionalArgs, ← hs] at go
  cases item with
  | Err =>
    simp only [driver.failed, WP.spec_ok]
    exact go.failed ext (by intro bad; cases bad) rfl
  | Ok k =>
    simp only [kind_ne, Std.bind_ok, show specTokenKind .LeftParen = .leftParen by rfl,
      show specTokenKind k.kind = (specToken k).kind by rfl]
    by_cases ok : (specToken k).kind = .leftParen
    · simp only [ite_eq_left ok, Bool.false_eq_true, ↓reduceIte, typed_call, WP.spec_ok]
      apply x.call_spec
      simp only [callAnswer, site, ↓reduceIte]
      simpa only [specScan, ok, ↓reduceIte] using go
    · simp only [ite_eq_right ok, ↓reduceIte, driver.failed, WP.spec_ok]
      simp only [specScan, ite_eq_right ok, ↓reduceIte] at go
      exact go.failed ext (by intro bad; cases bad) rfl

end Types
end seedbed_typescript.parser.driver.optional.Plan
