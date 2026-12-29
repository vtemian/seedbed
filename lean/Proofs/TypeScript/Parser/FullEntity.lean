import Proofs.TypeScript.Parser.FullEntityRest
import Proofs.TypeScript.Parser.FullHeads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.entity

open Spec.TypeScript

theorem read_entity_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_entity_name src s q ⦃ r out => full.AtPost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .entity_name ctx q.pos.val) ⦄ := by
  unfold read_entity_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    rw [show q.depth.val = d.val + 1 by scalar_tac, Full.Read.run_entity_name, Full.Read.entityNameReply]
    let inner := { q with depth := d }
    step with keyword_head.read_identifier_or_keyword_spec src s inner ctx hm hc h h32
      as ⟨r, t, hp⟩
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
    | Ok head =>
      obtain ⟨node, stop, tr, hit, rel, tokens⟩ := post
      have cursor := rel.1
      subst stop
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit]
      apply WP.spec_mono (entity_rest_loop_spec src t inner ctx head node _
        (by rw [ext.1, hm]) hc ext.2.1 h32 rel (Nat.lt_succ_self _))
      rintro ⟨_, _⟩ rest
      exact full.Post.prepend ext tokens Full.Read.entityRest_committed rest

theorem parse_entity_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_entity_name src s q ⦃ r out => full.AtPost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .entity_name ctx q.pos.val) ⦄ := by
  rw [parse_entity_name]
  simpa only [reader.Input.run_plain] using
    read_entity_name_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.entity
