import Proofs.TypeScript.Parser.DriverGroupsTrailing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {head : Head} {post : Post} {tr : Initial.Derivation}

private inductive Leading (src : Slice U8) (s t : full.Parser) (q : full.Request) :
    Option full.Items → Option (List Full.Node) → Usize → Prop where
  | absent (tokens : t.log.tokens = s.log.tokens) : Leading src s t q none none q.pos
  | present {items : full.Items} {vs : List Full.Node}
      (chunk : Chunk (specSource src) t items q.pos.val vs) :
      Leading src s t q (some items) (some vs) items.span.stop

private theorem keywords_spec {front : Option full.Items} {vs : Option (List Full.Node)} {pos : Usize}
    (ready : Setup src s q ctx head post) (ext : full.Extends s t) (ht : recorded s t tr)
    (lead : Leading src s t q front vs pos)
    (eq : read src q ctx = Initial.prependReply tr
      (Full.groupKeywords (specSource src) q.depth.val Full.driverRules (ctx.enter .parameterModifiers)
        q.pos.val pos.val vs)) :
    keywords src t head pos front ⦃ next u => Delivers src (q.depth.val + 1) post next u ⦄ := by
  simp only [keywords, ready.at_eq, Std.bind_ok]
  rw [Full.groupKeywords.eq_def] at eq
  apply WP.spec_bind (parse_words ready ext _)
  rintro ⟨r, u⟩ ⟨more, reply⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [reply.2] at eq
      cases lead with
      | absent tokens =>
        exact ready.onEmpty grow (reply.1.trans tokens) eq
      | present left =>
        exact finish_chunk ready grow (tr := tr) (by unfold recorded; rw [reply.1]; exact ht)
          (left.grow more) eq
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      refine ready.onError grow (by intro bad; cases bad) ?_
    case TooLarge => exact reply
    all_goals rw [eq, reply]; rfl
  | Ok b =>
    obtain ⟨v, _, rest, hit, ⟨rfl, resolves⟩, tokens⟩ := reply
    have right : full.ItemsRel (specSource src) u b v b.span.stop.val := ⟨rfl, resolves⟩
    obtain ⟨chunk, room⟩ := keyword_bounds hit right
    have trace := recorded_append (rest := rest) ht tokens
    rw [hit, Full.prependReply_append] at eq
    have seen : groups_static.contains u b ⦃ r => r = v.values.any Full.isStaticModifier ⦄ := by
      rw [groups_static.contains_spec right, WP.spec_ok]
    apply WP.spec_bind seen
    rintro _ rfl
    cases lead with
    | absent =>
      rw [WP.spec_ok]
      exact trailing_spec ready grow trace chunk eq
    | present left =>
      apply WP.spec_bind ((left.grow more).join right room)
      rintro out ⟨cursor, combined⟩
      rw [WP.spec_ok, ← cursor]
      rw [← cursor] at eq
      exact trailing_spec ready grow trace combined eq

theorem begin_spec (ready : Setup src s q ctx head post) :
    (do let next ← «begin» head; ok (next, s))
      ⦃ next t => Delivers src (q.depth.val + 1) post next t ⦄ := by
  simp only [«begin», ready.at_eq, ready.inner, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ready.children s (child q ctx q.pos) (.Items .DecoratorList)
      (ctx.enter .parameterModifiers) rfl ready.hm rfl ready.valid)
  intro r t result
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .decorator_list (ctx.enter .parameterModifiers) q.pos.val) at result
  obtain ⟨ext, reply⟩ := result
  cases r with
  | Err e =>
    cases e with
    | Pending d =>
      simp only [resume, first]
      exact ready.onPending ext (by rw [read, Full.modifierGroupsReply, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, first, WP.spec_ok]
      case Miss =>
        rw [ready.inner]
        apply keywords_spec ready ext (tr := {}) (by simp [recorded, reply.1]) (.absent reply.1)
        rw [read, Full.modifierGroupsReply, reply.2]
        cases Full.groupKeywords (specSource src) q.depth.val Full.driverRules
          (ctx.enter .parameterModifiers) q.pos.val q.pos.val none <;> rfl
      all_goals refine ready.onError ext (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [read, Full.modifierGroupsReply, reply]; rfl
  | Ok x =>
    obtain ⟨v, _, trace, hit, ⟨b, rfl, rfl, resolves⟩, tokens⟩ := reply
    have rel : full.ItemsRel (specSource src) t b v b.span.stop.val := ⟨rfl, resolves⟩
    have chunk := (decorator_bounds hit rel).1
    simp only [resume, first]
    apply keywords_spec ready ext (tr := trace) tokens (.present chunk)
    rw [read, Full.modifierGroupsReply, hit]

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .parameter ctx q.pos.val)) next t ⦄ := by
  have ready : Setup src s q ctx ⟨s.log.live, q, none⟩ (outcome src s q ctx) := by
    refine ⟨hm, hc, h, h32, ih, rfl, ?_, ?_, ?_, ?_⟩
    · intro t ext ht miss
      simp only [complete]
      apply WP.spec_bind (parameter.after_groups_none src s t q ctx hm hc h h32 ih ext ht miss)
      intro next done
      rw [WP.spec_ok]
      exact done
    · intro t a v tr ext ht rel hit
      simp only [complete]
      apply WP.spec_bind (parameter.after_groups_some src s t q ctx a v tr hm hc h h32 ih ext ht rel hit)
      intro next done
      rw [WP.spec_ok]
      exact done
    · intro t e ext ne reply
      unfold outcome
      apply Delivers.done
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact False.elim (ne rfl)
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
    · intro t target ext eq
      unfold outcome
      exact pending_spec h ext (by rw [eq]; rfl)
  rw [Full.run_incremental_parameter _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  exact begin_spec ready

end seedbed_typescript.parser.driver.groups
