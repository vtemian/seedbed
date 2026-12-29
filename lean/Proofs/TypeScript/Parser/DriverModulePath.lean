import Proofs.TypeScript.Parser.DriverModuleDot
import Proofs.TypeScript.Parser.FullTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_path

open Spec.TypeScript



theorem rest_loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (head : full.Parsed) (node : Full.Node) (fuel : Nat)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel src.spec s head node head.span.stop.val)
    (bound : src.spec.bytes.length - head.span.stop.val < fuel) :
    rest_loop src.src src.entry src.ahead src.javascript s q head
      ⦃ r out => full.AtPost src.spec s r out
      (Full.modulePathRest src.spec ctx head.span.stop.val q.depth.val node fuel) ⦄ := by
  induction fuel generalizing s head node with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    unfold rest_loop
    rw [Full.modulePathRest_succ]
    step with part_spec src s { q with pos := head.span.stop }
      ctx hm hc h h32 as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      cases e
      case Miss =>
        simp only [post.2]
        apply WP.spec_mono (finish_spec src t ctx head node (by rw [ext.1, hm])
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
      have progress := Full.moduleDot_progress hit
      have remaining := Full.moduleDot_remaining bound hit
      simp only [hit, hc]
      step with entity.qualify_spec (tr := first) ctx ext h32 (rel.grow ext) relation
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
        exact full.Post.prepend (first := first) grow trace Full.modulePathRest_committed rest

theorem path_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    path src s q ⦃ r out => full.AtPost src.spec s r out
      (Full.modulePathReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  rw [path, Full.modulePathReply, Full.moduleNameReply]
  step with namespace_word.read_namespace_name_spec src s q false ctx hm hc h h32 as ⟨r, t, hp⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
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
    apply WP.spec_mono (rest_loop_spec src t q ctx head node _
      (by rw [ext.1, hm]) hc ext.2.1 h32 rel (Nat.lt_succ_self _))
    rintro ⟨_, _⟩ rest
    exact full.Post.prepend ext tokens Full.modulePathRest_committed rest

end seedbed_typescript.parser.driver.module_path
