import Proofs.TypeScript.Parser.FullModifierTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.modifier_list

open Spec.TypeScript

theorem read_modifier_list_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_modifier_list src s q ⦃ r out => full.ItemsPost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .modifier_list ctx q.pos.val) ⦄ := by
  unfold read_modifier_list
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    rw [show q.depth.val = d.val + 1 by scalar_tac, Full.Read.run_modifier_list, Full.Read.modifierListReply]
    refine full.Post.tagged ?_
    unfold Full.Read.modifierChunkReply
    let inner := { q with depth := d }
    step with modifier.read_modifier_spec src s inner ctx hm hc h h32 as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok item =>
      obtain ⟨v, _, first, hit, ⟨rfl, _, child⟩, tokens⟩ := post
      have progress := Full.Read.modifier_progress hit
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit, List.nil_append]
      step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new full.NodeId) item.id
        (by change 0 < Usize.max; scalar_tac) as ⟨ids, hid⟩
      let items : full.Items := ⟨⟨q.pos, item.span.stop⟩, ids, false⟩
      have empty : full.Resolved (specSource src.src) t [] [] := rfl
      have kids : full.Resolved (specSource src.src) t ids.val [v] := by
        rw [hid]
        exact empty.push child
      have size : ids.val.length ≤ item.span.stop.val := by
        rw [hid]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) progress.1
      apply WP.spec_bind (read_modifier_rest_spec src t inner items [v] ctx
        (src.spec.length - item.span.stop.val + 1)
        (by rw [ext.1, hm]) hc ext.2.1 h32 kids progress.1.le progress.2 rfl size
        (Nat.lt_succ_self _))
      rintro ⟨r, u⟩ rest
      obtain ⟨grow, result⟩ := full.Post.prepend (first := first) ext tokens
        Full.Read.modifierRest_committed rest
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨grow, ?_⟩
        cases e
        case Miss => exact ⟨result.1, by rw [result.2]⟩
        case TooLarge => exact result
        all_goals rw [result]; rfl
      | Ok xs =>
        obtain ⟨values, stop, tr, found, rel, trace⟩ := result
        dsimp only [items, inner] at found rel
        rw [found]
        simp
        step with starts_static_spec src q.pos u.mode as ⟨static, hs⟩
        rw [grow.1, ← hm] at hs
        rw [← hs]
        cases static
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_mono (modifier_tail_spec src u inner xs values ctx
            (by rw [grow.1, hm]) hc grow.2.1 h32 rel)
          rintro ⟨_, _⟩ tail
          exact full.Post.prepend grow trace Full.Read.modifierTail_committed tail
        · simp only [↓reduceIte, WP.spec_ok]
          exact ⟨grow, values, stop, tr, rfl, rel.1, trace⟩

theorem parse_modifier_list_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_modifier_list src s q ⦃ r out => full.ItemsPost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .modifier_list ctx q.pos.val) ⦄ := by
  rw [parse_modifier_list]
  simpa only [reader.Input.run_plain] using
    read_modifier_list_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.modifier_list
