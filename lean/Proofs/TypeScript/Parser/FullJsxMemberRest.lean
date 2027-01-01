import Proofs.TypeScript.Parser.FullJsxMemberStep
import Proofs.TypeScript.Parser.FullTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem suffix_committed {src : Full.Read.Input} {ctx : Initial.Context} {d : Nat} {dot : Token}
    {node : Full.Node} :
    Full.jsxMemberStep ctx node (Full.Read.jsxMemberSuffix src ctx d dot) ≠ .fail .miss := by
  unfold Full.Read.jsxMemberSuffix
  have hn := Full.Read.jsxMemberProperty_committed (src := src) (ctx := ctx) (pos := dot.span.stop) (d := d)
  cases hx : Full.Read.jsxMemberProperty src ctx dot.span.stop d with
  | hit => simp [Initial.prependReply, Full.jsxMemberStep]
  | fail reason => cases reason <;> simp_all [Initial.prependReply, Full.jsxMemberStep]

theorem member_rest_loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (head : full.Parsed) (node : Full.Node) (fuel : Nat)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel (specSource src.src) s head node head.span.stop.val)
    (bound : src.spec.length - head.span.stop.val < fuel) :
    member_rest_loop src.src src.entry src.ahead src.javascript s q head
      ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.jsxMemberRest src.spec ctx head.span.stop.val q.depth.val node fuel) ⦄ := by
  induction fuel generalizing s head node with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    unfold member_rest_loop
    rw [Full.Read.jsxMemberRest_succ]
    step with member_dot_spec src s head.span.stop as ⟨r, hr⟩
    rw [← hm] at hr
    cases r with
    | Err e =>
      obtain ⟨reason, he, post⟩ := hr
      rw [Full.Read.jsxMemberPartReply, he]
      cases e <;> simp only [WP.spec_ok]
      case Miss =>
        have miss := post.2
        cases miss
        exact ⟨.refl h, node, head.span.stop.val, {}, rfl, rel, by simp⟩
      case TooLarge => exact ⟨.refl h, post⟩
      all_goals
        unfold full.FailurePost at post
        cases post
        exact ⟨.refl h, rfl⟩
    | Ok dot =>
      simp only [jsx_word.WordPost] at hr
      have limits := (Full.Read.scan_valid (src := src.spec) (Full.jsxMemberDot_hit hr).1).1.1.bounds
      have stepEq : Full.Read.jsxMemberPartReply src.spec ctx head.span.stop.val q.depth.val =
          Full.Read.jsxMemberSuffix src.spec ctx q.depth.val (specToken dot) := by
        rw [Full.Read.jsxMemberPartReply, hr]
      step with member_step_spec src s q ctx head dot node hm hc h h32 rel limits.1 limits.2
        as ⟨r, t, hp⟩
      obtain ⟨ext, post⟩ := hp
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨ext, ?_⟩
        cases e
        case Miss => exact False.elim (suffix_committed post.2)
        case TooLarge => exact post
        all_goals rw [stepEq, post]; rfl
      | Ok next =>
        obtain ⟨value, stop, tr, hit, relation, tokens⟩ := post
        have hstop := relation.1
        subst stop
        rw [← stepEq] at hit
        have remaining := Full.Read.jsxMemberPart_remaining bound hit
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit]
        apply WP.spec_mono (ih t next value (by rw [ext.1, hm]) ext.2.1 relation remaining)
        rintro ⟨_, _⟩ rest
        exact full.Post.prepend ext tokens Full.Read.jsxMemberRest_committed rest

end seedbed_typescript.parser.jsx_member
