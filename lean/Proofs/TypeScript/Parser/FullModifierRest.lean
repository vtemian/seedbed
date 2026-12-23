import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.FullModifierWord
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.ModifierListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.modifier_list

open Spec.TypeScript

theorem starts_static_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    starts_static src pos mode ⦃ r => r = Full.startsStatic (specSource src) pos.val (specMode mode) ⦄ := by
  unfold starts_static Full.startsStatic
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [← hi]
  cases item with
  | Err => simp [specScan]
  | Ok x =>
    simp only [specScan, kind_eq, WP.spec_ok, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwStatic = .kwStatic by rfl]
    apply Bool.eq_iff_iff.mpr
    simp

theorem non_static_modifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    non_static_modifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Full.nonStaticModifierReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  unfold non_static_modifier Full.nonStaticModifierReply
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwStatic = .kwStatic by rfl]
    by_cases hk : specTokenKind x.kind = .kwStatic
    · simp only [ite_eq_left hk, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    · simp only [ite_eq_right hk]
      exact modifier.parse_modifier_spec src s q ctx hm hc h h32

def ModifierRel (src : Source) (start : Nat) (s : full.Parser) (items : full.Items)
    (v : Initial.Items Full.Node) (stop : Nat) : Prop :=
  full.ItemsRel src s items v stop ∧ items.span.start.val = start ∧ items.trailing_comma = false ∧
  items.values.val.length ≤ items.span.stop.val ∧ full.Resolved src s items.values.val v.values

private theorem bind_next {A B C : Type} (x : Result A) (f : A → Result B) (g : B → Result C) :
    (x >>= f) >>= g = x >>= (fun a => f a >>= g) := by
  cases x <;> rfl

theorem modifier_rest_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (items : full.Items) (values : List Full.Node) (ctx : Initial.Context)
    (fuel : Nat) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ids : full.Resolved (specSource src) s items.values.val values)
    (lo : items.span.start.val ≤ items.span.stop.val)
    (hi : items.span.stop.val ≤ (specSource src).length)
    (nt : items.trailing_comma = false)
    (len : items.values.val.length ≤ items.span.stop.val)
    (bound : (specSource src).length - items.span.stop.val < fuel) :
    modifier_rest src s q items ⦃ r out =>
      full.Post (ModifierRel (specSource src) items.span.start.val) s r out
        (Full.modifierRest (specSource src) ctx items.span.stop.val q.depth.val
          items.span.start.val values fuel) ⦄ := by
  induction fuel generalizing s items values with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    unfold modifier_rest
    rw [modifier_rest_loop, bind_next, Full.modifierRest_succ]
    step with non_static_modifier_spec src s { q with pos := items.span.stop } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    have kept := ids.grow (t := t) ext.2.2.1
    cases r with
    | Err e =>
      cases e <;> simp only [Std.bind_ok, WP.spec_ok]
      case Miss =>
        have rel := kept.toItems (items := items) lo hi
        rw [nt] at rel
        rw [post.2]
        exact ⟨ext, _, _, _, rfl, ⟨rel, rfl, nt, len, kept⟩, by simp [post.1]⟩
      case TooLarge => exact ⟨ext, post⟩
      all_goals exact ⟨ext, by rw [post]; rfl⟩
    | Ok item =>
      obtain ⟨v, _, first, hit, ⟨rfl, _, child⟩, tokens⟩ := post
      obtain ⟨progress, limit⟩ := Full.nonStaticModifier_progress hit
      change items.span.stop.val < item.span.stop.val at progress
      have remaining := Full.nonStaticModifier_remaining bound hit
      simp only [hit, bind_next]
      step with alloc.vec.Vec.push_spec items.values item.id (by scalar_tac) as ⟨xs, hx⟩
      let next : full.Items := ⟨⟨items.span.start, item.span.stop⟩, xs, items.trailing_comma⟩
      have kids : full.Resolved (specSource src) t xs.val (values ++ [v]) := by
        rw [hx]
        exact kept.push child
      have size : xs.val.length ≤ item.span.stop.val := by
        rw [hx, List.length_append, List.length_singleton]
        exact Nat.le_trans (Nat.succ_le_succ len) progress
      apply WP.spec_mono (ih t next _ (by rw [ext.1, hm]) ext.2.1 kids
        (lo.trans progress.le) limit nt size remaining)
      rintro ⟨_, _⟩ rest
      exact full.Post.prepend ext tokens Full.modifierRest_committed rest

end seedbed_typescript.parser.modifier_list
