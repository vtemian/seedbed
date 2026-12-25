import Spec.TypeScript.Full.ReadProgress
import Proofs.TypeScript.Parser.FullCheckedStop
import Proofs.TypeScript.Parser.FullNamespaceName
import Spec.TypeScript.Full.ReadExportNamespaceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.export_namespace

open Spec.TypeScript

private theorem tail_error {α : Type} {s t out : full.Parser} {e : error.ParseError}
    {inner : Initial.Reply α} {outer : Initial.Reply Full.Node}
    (post : full.FailurePost t out e inner) (commit : inner ≠ .fail .miss)
    (pass : ∀ reason, inner = .fail reason → outer = .fail reason) :
    full.FailurePost s out e outer := by
  cases e
  case Miss => exact False.elim (commit post.2)
  case TooLarge => exact post
  all_goals exact pass _ post

theorem export_namespace_tail_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (depth : Usize)
    (ctx : Initial.Context) (pos : Nat) (kw marker ns : token.Token)
    (hm : ctx.mode = specMode t.mode) (grow : full.Extends s t) (h32 : U32.max < Usize.max)
    (bounds : kw.span.start.val ≤ ns.span.stop.val ∧ ns.span.stop.val ≤ src.spec.length)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++
      Full.HintReport.bare [specToken kw, specToken marker, specToken ns]) :
    export_namespace_tail src t ⟨ns.span.stop, depth, full.project ctx⟩ kw.span.start ⦃ r out =>
      full.NodePost (specSource src.src) s r out (Full.Read.exportNamespaceTail src.spec ctx pos
        depth.val (specToken kw) (specToken marker) (specToken ns)) ⦄ := by
  unfold export_namespace_tail Full.Read.exportNamespaceTail
  rw [show (specToken ns).span.stop = ns.span.stop.val by rfl]
  have readName := namespace_word.read_namespace_name_spec src t ⟨ns.span.stop, depth, full.project ctx⟩
    false ctx hm rfl grow.2.1 h32
  simp only [Bool.false_eq_true, ↓reduceIte] at readName
  step with readName as ⟨r, u, hp⟩
  obtain ⟨extended, post⟩ := hp
  have he := grow.trans extended
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨he, tail_error post (Full.Read.namespaceName_committed false _) ?_⟩
    intro reason h
    rw [h]
  | Ok p =>
    obtain ⟨v, next, first, hit, rel, firstLog⟩ := post
    obtain ⟨rfl, _, child⟩ := rel
    have progress := Full.Read.run_progress Full.grammar_checked (r := .identifier_reference)
      (by rfl) bounds.2 (Full.Read.namespaceName_hit hit)
    simp [core.result.Result.Insts.CoreOpsTry.branch, hit]
    step with jump.read_checked_stop_spec src u ⟨p.span.stop, depth, full.project ctx⟩
      ctx (hm.trans (congrArg specMode extended.1.symm)) rfl extended.2.1 progress.2 as ⟨r, state, hp⟩
    obtain ⟨lastExt, result⟩ := hp
    have ext := he.trans lastExt
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, tail_error result Full.Read.checkedStopReply_committed ?_⟩
      intro reason h
      rw [h]
      rfl
    | Ok stop =>
      obtain ⟨value, last, rest, finish, ⟨limit, rfl, rfl⟩, lastLog⟩ := result
      have span := Nat.le_trans bounds.1 (Nat.le_trans progress.1.le limit.1)
      have resolved := child.grow (b := state) lastExt.2.2.1
      unfold full.Means at resolved
      simp [finish, Full.exportNamespaceFinish]
      refine full.push_node_spec ext h32 ?_ rfl ?_
      · rw [full.decodeNode, ite_eq_left (And.intro span limit.2)]
        simp [resolved, full.fullFlags_project, Full.Node.inContext, specSpan]
        rfl
      · simp [lastLog, firstLog, tokens, Initial.Derivation.append]

end seedbed_typescript.parser.export_namespace
