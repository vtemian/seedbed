import Proofs.TypeScript.Parser.Build
import Proofs.TypeScript.Parser.WholeEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

theorem end_of_file_spec (src : Slice U8) (s : Parser) (pos : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    end_of_file src s pos ⦃ r out => NodePost (specSource src) s r out
      (eofReply (specSource src) (specMode s.mode) pos.val) ⦄ := by
  unfold end_of_file
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [eofReply, ← hi]
  cases item with
  | Err e => simp [specScan, NodePost, Post, h]
  | Ok x =>
    have eof : specTokenKind .Eof = .eof := rfl
    have hx : (specToken x).kind = specTokenKind x.kind := rfl
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      kind_eq, eof, specScan, hx]
    by_cases he : specTokenKind x.kind = .eof
    · simp [he]
      step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          NodePost, Post, h, hl]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply Parser.parser_node_hit _ s { s with log } _ _ _ _ h32 rfl hv (by simp)
      · rw [ht]
        exact List.prefix_append ..
      · simp [ht]
      · have hb := (scan_valid (t := specToken x) hi.symm).1.2.2
        simp only [hx, ite_eq_left he] at hb
        have hlo : x.span.start.val = (specSource src).length := congrArg Span.start hb
        have hhi : x.span.stop.val = (specSource src).length := congrArg Span.stop hb
        simp [decodeNode, decodeKind, hlo, hhi, specToken]
    · simp [he, NodePost, Post, h, specToken, specSpan]

end seedbed_typescript.parser.file
