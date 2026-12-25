import Proofs.TypeScript.Parser.FullModifierRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.modifier_list

open Spec.TypeScript

private theorem choice_prepend {α : Type} {first : Initial.Derivation}
    {a b : Initial.Reply α} (ha : a ≠ .fail .miss) :
    Initial.choiceReply (Initial.prependReply first a) b = Initial.prependReply first a := by
  cases a with
  | hit => rfl
  | fail reason => cases reason <;> first | rfl | contradiction

theorem modifier_items_post {src : Source} {start : Nat} {s out : full.Parser}
    {r : core.result.Result full.Items error.ParseError} {ans : Initial.Reply (Initial.Items Full.Node)}
    (post : full.Post (ModifierRel src start) s r out ans) :
    full.ItemsPost src s r out ans := by
  obtain ⟨ext, hp⟩ := post
  refine ⟨ext, ?_⟩
  cases r with
  | Err => exact hp
  | Ok =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := hp
    exact ⟨v, stop, tr, hit, rel.1, tokens⟩

theorem modifier_tail_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (items : full.Items) (v : Initial.Items Full.Node) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) {start stop : Nat}
    (rel : ModifierRel (specSource src.src) start s items v stop) :
    modifier_tail src s q items ⦃ r out => full.ItemsPost (specSource src.src) s r out
      (Full.Read.modifierTail src.spec ctx stop q.depth.val start v.values) ⦄ := by
  obtain ⟨hi, rfl, nt, len, ids⟩ := rel
  obtain ⟨lo, _⟩ := hi.bounds
  unfold modifier_tail Full.Read.modifierTail Full.Read.modifierChunkReply
  rw [hi.1]
  step with modifier.read_modifier_spec src s { q with pos := items.span.stop } ctx hm hc h h32
    as ⟨r, t, hp⟩
  obtain ⟨ext, post⟩ := hp
  have kept := ids.grow (t := t) ext.2.2.1
  cases r with
  | Err e =>
    cases e <;> simp only [WP.spec_ok]
    case Miss =>
      have same := kept.toItems (items := items) lo hi.bounds.2
      rw [nt] at same
      rw [post.2]
      exact ⟨ext, _, _, _, rfl, same, by simp [post.1]⟩
    case TooLarge => exact ⟨ext, post⟩
    all_goals exact ⟨ext, by rw [post]; rfl⟩
  | Ok item =>
    obtain ⟨value, _, first, hit, ⟨rfl, _, child⟩, tokens⟩ := post
    obtain ⟨progress, limit⟩ := Full.Read.modifier_progress hit
    change items.span.stop.val < item.span.stop.val at progress
    simp only [hit, choice_prepend Full.Read.modifierRest_committed]
    step with alloc.vec.Vec.push_spec items.values item.id (by scalar_tac) as ⟨xs, hx⟩
    let next : full.Items := ⟨⟨items.span.start, item.span.stop⟩, xs, items.trailing_comma⟩
    have kids : full.Resolved (specSource src.src) t xs.val (v.values ++ [value]) := by
      rw [hx]
      exact kept.push child
    have size : xs.val.length ≤ item.span.stop.val := by
      rw [hx, List.length_append, List.length_singleton]
      exact Nat.le_trans (Nat.succ_le_succ len) progress
    apply WP.spec_mono (read_modifier_rest_spec src t q next _ ctx _ (by rw [ext.1, hm]) hc
      ext.2.1 h32 kids (lo.trans progress.le) limit nt size (Nat.lt_succ_self _))
    rintro ⟨_, _⟩ rest
    exact full.Post.prepend ext tokens Full.Read.modifierRest_committed (modifier_items_post rest)

end seedbed_typescript.parser.modifier_list
