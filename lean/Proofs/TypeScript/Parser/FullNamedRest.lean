import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.FullNamedEntry
import Spec.TypeScript.Full.ReadNamedRestRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named_list

open Spec.TypeScript

theorem named_rest_loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (importing : Bool) (items : full.Items) (values : List Full.Node) (ctx : Initial.Context)
    (fuel : Nat) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ids : full.Resolved (specSource src.src) s items.values.val values)
    (lo : items.span.start.val ≤ items.span.stop.val)
    (hi : items.span.stop.val ≤ (specSource src.src).length)
    (nt : items.trailing_comma = false)
    (len : items.values.val.length ≤ items.span.stop.val)
    (bound : (specSource src.src).length - items.span.stop.val < fuel) :
    named_rest_loop src.src src.entry src.ahead src.javascript s q importing items
      ⦃ r out => full.ItemsPost (specSource src.src) s r out
      (Full.Read.namedRest src.spec ctx items.span.stop.val q.depth.val importing
        items.span.start.val values fuel) ⦄ := by
  induction fuel generalizing s items values with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    unfold named_rest_loop
    rw [Full.Read.namedRest_succ]
    step with read_named_comma_spec src s items.span.stop ctx hm h as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      cases e <;> simp only [WP.spec_ok]
      case Miss =>
        have rel := (ids.grow (t := t) ext.2.2.1).toItems (items := items) lo hi
        rw [nt] at rel
        rw [post.2]
        exact ⟨ext, _, _, _, rfl, rel, by simp [post.1]⟩
      case TooLarge => exact ⟨ext, post⟩
      all_goals exact ⟨ext, by rw [post]; rfl⟩
    | Ok pos =>
      obtain ⟨_, _, first, comma, ⟨rfl, rfl⟩, tokens⟩ := post
      have step1 := (Full.Read.namedCommaReply_progress comma).2
      rw [comma]
      step with named_entry_spec src t { q with pos } importing ctx (by rw [ext.1, hm]) hc
        ext.2.1 h32 as ⟨r, u, hp⟩
      obtain ⟨more, post⟩ := hp
      have grow := ext.trans more
      have kept := ids.grow (t := u) grow.2.2.1
      cases r with
      | Err e =>
        cases e <;> simp only [WP.spec_ok]
        case Miss =>
          rw [post.2]
          let trailing : full.Items := ⟨⟨items.span.start, pos⟩, items.values, true⟩
          have rel := kept.toItems (items := trailing) (lo.trans step1.1.le) step1.2
          exact ⟨grow, _, _, _, rfl, rel, by rw [post.1]; exact tokens⟩
        case TooLarge => exact ⟨grow, post⟩
        all_goals exact ⟨grow, by rw [post]; rfl⟩
      | Ok item =>
        obtain ⟨v, _, last, hit, ⟨rfl, _, child⟩, trace⟩ := post
        have step2 := Full.Read.namedEntry_progress step1.2 hit
        have progress := step1.1.trans step2.1
        have remaining := Full.Read.namedPair_remaining bound comma hit
        rw [hit]
        step with alloc.vec.Vec.push_spec items.values item.id (by scalar_tac) as ⟨xs, hx⟩
        let next : full.Items := ⟨⟨items.span.start, item.span.stop⟩, xs, items.trailing_comma⟩
        have kids : full.Resolved (specSource src.src) u xs.val (values ++ [v]) := by
          rw [hx]
          exact kept.push child
        have size : xs.val.length ≤ item.span.stop.val := by
          rw [hx, List.length_append, List.length_singleton]
          exact Nat.le_trans (Nat.succ_le_succ len) progress
        apply WP.spec_mono (ih u next _ (by rw [grow.1, hm]) grow.2.1 kids
          (lo.trans progress.le) step2.2 nt size remaining)
        rintro ⟨_, _⟩ rest
        exact full.Post.prepend (first := first.append last) grow
          (by simp [trace, tokens]) Full.Read.namedRest_committed rest

end seedbed_typescript.parser.named_list
