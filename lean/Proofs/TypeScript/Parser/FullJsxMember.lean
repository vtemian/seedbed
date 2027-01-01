import Proofs.TypeScript.Parser.FullJsxBase
import Proofs.TypeScript.Parser.FullJsxMemberRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem read_jsx_member_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsx_member_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsx_member_name ctx q.pos.val) ⦄ := by
  unfold read_jsx_member_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_jsx_member_name, Full.Read.jsxMemberNameReply]
    rcases s with ⟨mode, log, nodes⟩
    cases mode with
    | Ts =>
      have off : ctx.mode ≠ .tsx := by rw [hm]; exact (by decide : Mode.ts ≠ .tsx)
      simp [off]
      exact ⟨.refl h, rfl, rfl⟩
    | Tsx =>
      let s : full.Parser := ⟨.Tsx, log, nodes⟩
      have on : ctx.mode = .tsx := hm
      rw [ite_eq_left on, hm, hc]
      simp
      step with jsx_word.jsx_identifier_spec src s q.pos false as ⟨r, hr⟩
      cases r with
      | Err e =>
        obtain ⟨_, he, post⟩ := hr
        simp [he, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, post⟩
      | Ok base =>
        simp only [jsx_word.WordPost] at hr
        have hs := (Full.jsxWordReply_hit hr).1
        simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have bounds := reader.scanned_bounds (src := specSource src.src) (x := base) hs
        rw [Full.Read.jsxMemberPartReply, hm, show (specToken base).span.stop = base.span.stop.val by rfl]
        step with member_dot_spec src s base.span.stop as ⟨r, hr⟩
        cases r with
        | Err e =>
          obtain ⟨_, he, post⟩ := hr
          simp [he, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, post⟩
        | Ok dot =>
          simp only [jsx_word.WordPost] at hr
          have hdots := (Full.Read.scan_valid (src := src.spec) (Full.jsxMemberDot_hit hr).1).1.1.bounds
          simp only [hr, Std.bind_ok]
          step as ⟨i, hi⟩
          rw [show d = i.val by scalar_tac]
          step with record_base_spec (src := specSource src.src) (ctx := ctx)
            (s := s) (x := base) (marks := []) h h32 bounds as ⟨r, t, hp⟩
          obtain ⟨ext, post⟩ := hp
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            refine ⟨ext, ?_⟩
            cases e
            case Miss => cases post.2
            case TooLarge => exact post
            all_goals cases post
          | Ok first =>
            obtain ⟨node, pos, tr, hit, rel, tokens⟩ := post
            cases hit
            have eq := rel.1
            simp only [Std.bind_ok]
            let request : full.Request := ⟨q.pos, i, full.project ctx⟩
            step with member_step_spec src t request ctx first dot (Full.Node.jsxBase ctx (specToken base))
              (by rw [ext.1, hm]) rfl ext.2.1 h32 (eq ▸ rel) (eq ▸ hdots.1) hdots.2 as ⟨r, u, hp⟩
            obtain ⟨more, post⟩ := hp
            have grow := ext.trans more
            cases r with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              refine ⟨grow, ?_⟩
              cases e
              case Miss => exact False.elim (suffix_committed post.2)
              case TooLarge => exact post
              all_goals rw [post]; rfl
            | Ok head =>
              obtain ⟨node, stop, tr, hit, relation, firstLog⟩ := post
              have he := relation.1
              subst stop
              simp only [Std.bind_ok, hit, Full.Read.jsxMemberStart]
              apply WP.spec_mono (member_rest_loop_spec src u request ctx head node _
                (by rw [grow.1, hm]) rfl grow.2.1 h32 relation (Nat.lt_succ_self _))
              rintro ⟨_, _⟩ rest
              refine full.Post.mark ?_ _ _ _
              refine full.Post.prepend grow ?_ Full.Read.jsxMemberRest_committed rest
              simp [firstLog, tokens]

theorem parse_jsx_member_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_member_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_member_name ctx q.pos.val) ⦄ := by
  rw [parse_jsx_member_name]
  simpa only [reader.Input.run_plain] using
    read_jsx_member_name_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jsx_member
