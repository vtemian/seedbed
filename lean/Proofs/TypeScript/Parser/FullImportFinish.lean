import Proofs.TypeScript.Parser.FullImportBindings
import Spec.TypeScript.Full.ImportClauseBounds
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

theorem clause_finish_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (start : Usize) (phase : Full.ImportPhase) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (left : start.val ≤ q.pos.val ∨ ∃ t,
      Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok t ∧ start.val = t.span.start) :
    clause_finish src s q start (full.projectPhase phase) ⦃ r out =>
      full.NodePost (specSource src) s r out
        (Full.importClauseFinish ctx start.val phase
          (Full.importBindingsReply (specSource src) ctx q.pos.val q.depth.val)) ⦄ := by
  unfold clause_finish
  step with import_bindings_spec src s q ctx hm hc h h32 as ⟨r, t, hp⟩
  obtain ⟨ext, post⟩ := hp
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok b =>
    obtain ⟨⟨key, group⟩, _, tr, hit, ⟨rfl, first, second⟩, tokens⟩ := post
    have bounds := Full.importBindingsReply_bounds left hit
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit,
      Full.importClauseFinish, Full.Node.importClause, hc]
    refine full.push_node_spec ext h32 ?_ rfl tokens
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [first, second, full.decode_projectPhase]
    rfl

end seedbed_typescript.parser.clause
