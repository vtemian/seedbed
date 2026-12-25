import Proofs.TypeScript.Parser.FullNamedRest
import Spec.TypeScript.Full.ReadNamedListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named_list

open Spec.TypeScript

theorem named_items_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (importing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : q.pos.val ≤ (specSource src.src).length) :
    named_items src s q importing ⦃ r out => full.ItemsPost (specSource src.src) s r out
      (Full.Read.namedItemsReply src.spec ctx q.pos.val q.depth.val importing) ⦄ := by
  unfold named_items Full.Read.namedItemsReply
  step with named_entry_spec src s q importing ctx hm hc h h32 as ⟨r, t, hp⟩
  obtain ⟨ext, post⟩ := hp
  cases r with
  | Err e =>
    cases e <;> simp only [WP.spec_ok]
    case Miss =>
      rw [post.2]
      let empty : full.Items := ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new _, false⟩
      have ids : full.Resolved (specSource src.src) t empty.values.val [] := rfl
      exact ⟨ext, _, _, _, rfl, ids.toItems (items := empty) (Nat.le_refl _) hi, by simp [post.1]⟩
    case TooLarge => exact ⟨ext, post⟩
    all_goals exact ⟨ext, by rw [post]; rfl⟩
  | Ok item =>
    obtain ⟨v, _, tr, hit, ⟨rfl, _, child⟩, tokens⟩ := post
    have progress := Full.Read.namedEntry_progress hi hit
    rw [hit]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new full.NodeId) item.id
      (by change 0 < Usize.max; scalar_tac) as ⟨ids, hid⟩
    let items : full.Items := ⟨⟨q.pos, item.span.stop⟩, ids, false⟩
    have empty : full.Resolved (specSource src.src) t [] [] := rfl
    have rel : full.Resolved (specSource src.src) t ids.val [v] := by
      rw [hid]
      exact empty.push child
    have size : ids.val.length ≤ item.span.stop.val := by
      rw [hid]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) progress.1
    apply WP.spec_mono (named_rest_loop_spec src t q importing items [v] ctx _
      (by rw [ext.1, hm]) hc ext.2.1 h32 rel progress.1.le progress.2 rfl size (Nat.lt_succ_self _))
    rintro ⟨_, _⟩ rest
    exact full.Post.prepend ext tokens Full.Read.namedRest_committed rest

end seedbed_typescript.parser.named_list
