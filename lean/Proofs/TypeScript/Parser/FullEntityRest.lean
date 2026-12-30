import Proofs.TypeScript.Parser.FullEntityFinish
import Proofs.TypeScript.Parser.FullTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.entity

open Spec.TypeScript

theorem entity_rest_loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (head : full.Parsed) (node : Full.Node) (fuel : Nat)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel (specSource src.src) s head node head.span.stop.val)
    (bound : src.spec.length - head.span.stop.val < fuel) :
    entity_rest_loop src.src src.entry src.ahead src.javascript s q head
      ⦃ r out => full.AtPost (specSource src.src) s r out
      (Full.Read.entityRest src.spec ctx head.span.stop.val q.depth.val node fuel) ⦄ := by
  induction fuel generalizing s head node with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    unfold entity_rest_loop
    rw [Full.Read.entityRest_succ]
    step with qualified.read_qualified_name_spec src s { q with pos := head.span.stop }
      ctx hm hc h h32 as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      cases e
      case Miss =>
        simp only [post.2]
        apply WP.spec_mono (read_finish_entity_spec src t ctx head node (by rw [ext.1, hm])
          ext.2.1 (rel.grow ext))
        rintro ⟨_, _⟩ finish
        exact full.Post.retry ext post.1 finish
      all_goals simp only [WP.spec_ok]
      case TooLarge => exact ⟨ext, post⟩
      all_goals exact ⟨ext, by rw [post]; rfl⟩
    | Ok right =>
      obtain ⟨value, stop, first, hit, relation, tokens⟩ := post
      have hstop := relation.1
      subst stop
      have progress := Full.Read.entityPart_progress hit
      have remaining := Full.Read.entityPart_remaining (src := src.spec) bound hit
      let marked := { first with marks :=
        ⟨.entity_name, "qualified", head.span.stop.val, right.span.stop.val⟩ :: first.marks }
      simp only [hit, hc]
      step with qualify_spec (tr := marked) ctx ext h32 (rel.grow ext) relation
        progress.1.le tokens as ⟨r, u, result⟩
      obtain ⟨grow, part⟩ := result
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨grow, ?_⟩
        cases e
        case TooLarge => exact part
        all_goals simp [full.FailurePost] at part
      | Ok next =>
        obtain ⟨_, _, _, okStep, nextRel, trace⟩ := part
        cases okStep
        have cursor := nextRel.1
        rw [cursor] at nextRel remaining
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        apply WP.spec_mono (ih u next _ (by rw [grow.1, hm]) grow.2.1 nextRel remaining)
        rintro ⟨_, _⟩ rest
        rw [← cursor] at rest
        exact full.Post.prepend (first := marked) grow trace Full.Read.entityRest_committed rest

end seedbed_typescript.parser.entity
