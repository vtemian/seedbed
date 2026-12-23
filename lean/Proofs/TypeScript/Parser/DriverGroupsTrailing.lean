import Proofs.TypeScript.Parser.DriverGroupsLast
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {a : full.Items} {xs : List Full.Node} {tr : Initial.Derivation} {seen : Bool}

abbrev decoratorsAt (src : Slice U8) (q : full.Request) (ctx : Initial.Context) (pos : Usize) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
    .decorator_list (ctx.enter .parameterModifiers) pos.val

private theorem rest_spec (ready : Setup src s q ctx) (ext : full.Extends s t)
    (ht : recorded s t tr) (chunk : Chunk (specSource src) t a q.pos.val xs)
    (eq : read src q ctx = Initial.prependReply tr
      (Full.groupAfterRest (specSource src) q.depth.val (ctx.enter .parameterModifiers) q.pos.val seen
        (Full.modifierRest (specSource src) (ctx.enter .parameterModifiers) a.span.stop.val
          q.depth.val q.pos.val xs ((specSource src).length - a.span.stop.val + 1)))) :
    (do
      let (r, u) ← modifier_list.modifier_rest src t (child q ctx a.span.stop) a
      match r with
      | .Ok items =>
        if seen then
          let next ← parameter.after_groups src u ⟨s.log.live, q⟩ (some items)
          ok (next, u)
        else last src u ⟨s.log.live, q⟩ items
      | .Err e =>
        let next ← failed e
        ok (next, u))
      ⦃ next u => Delivers src (q.depth.val + 1) (outcome src s q ctx) next u ⦄ := by
  have len : a.values.val.length ≤ a.span.stop.val := by
    rw [chunk.rel.length]
    exact chunk.len
  have spec := modifier_list.modifier_rest_spec src t (child q ctx a.span.stop) a xs
    (ctx.enter .parameterModifiers) _ (ready.mode ext) rfl ext.2.1 ready.wide
    chunk.rel.resolved chunk.rel.bounds.1 chunk.rel.bounds.2 chunk.plain len (Nat.lt_succ_self _)
  rw [chunk.start_eq] at spec
  apply WP.spec_bind spec
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.modifierRest_committed post.2)
    case TooLarge => exact post
    all_goals rw [eq, post]; rfl
  | Ok b =>
    obtain ⟨v, stop, rest, hit, rel, tokens⟩ := post
    have cursor := rel.1.1
    subst stop
    have trace := recorded_append (rest := rest) ht tokens
    change Full.modifierRest (specSource src) (ctx.enter .parameterModifiers)
      a.span.stop.val q.depth.val q.pos.val xs _ = _ at hit
    rw [hit, Full.groupAfterRest] at eq
    cases seen with
    | true =>
      simp only [↓reduceIte] at eq ⊢
      exact finish ready grow trace rel.1 eq
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Full.prependReply_append] at eq ⊢
      exact last_spec ready grow trace (Chunk.ofRest rel) eq

theorem trailing_spec (ready : Setup src s q ctx) (ext : full.Extends s t)
    (ht : recorded s t tr) (chunk : Chunk (specSource src) t a q.pos.val xs)
    (eq : read src q ctx = Initial.prependReply tr
      (Full.groupTrailing (specSource src) q.depth.val (ctx.enter .parameterModifiers)
        q.pos.val a.span.stop.val seen xs (decoratorsAt src q ctx a.span.stop))) :
    Delivers src (q.depth.val + 1) (outcome src s q ctx)
      (.Call (.Items .DecoratorList) (child q ctx a.span.stop)
        (.GroupTrailing ⟨⟨s.log.live, q⟩, a, seen⟩)) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ready.children t (child q ctx a.span.stop) (.Items .DecoratorList)
      (ctx.enter .parameterModifiers) rfl (ready.mode ext) rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
    (decoratorsAt src q ctx a.span.stop) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have left := chunk.grow more
  cases r with
  | Err e =>
    cases e with
    | Pending target =>
      simp only [resume, trailing]
      exact pending_spec ready.valid grow (by rw [eq, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, trailing, WP.spec_ok]
      case Miss =>
        rw [reply.2] at eq
        exact finish_chunk ready grow (tr := tr) (by unfold recorded; rw [reply.1]; exact ht) left eq
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [eq, reply]; rfl
  | Ok x =>
    obtain ⟨v, _, rest, hit, ⟨b, rfl, rfl, resolves⟩, tokens⟩ := reply
    have rel : full.ItemsRel (specSource src) u b v b.span.stop.val := ⟨rfl, resolves⟩
    have room := (decorator_bounds hit rel).2
    rw [hit, Full.groupTrailing, Full.prependReply_append] at eq
    simp only [resume, trailing, ready.at_eq, Std.bind_ok]
    apply WP.spec_bind (left.join rel room)
    rintro out ⟨cursor, combined⟩
    rw [← cursor] at eq ⊢
    exact rest_spec ready grow (recorded_append (rest := rest) ht tokens) combined eq

end seedbed_typescript.parser.driver.groups
