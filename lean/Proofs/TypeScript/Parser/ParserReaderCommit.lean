import Proofs.TypeScript.Parser.ParserReader
import Proofs.TypeScript.Parser.Trace
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def Committed (log : trace.Trace) (xs : List Token)
    (r : core.result.Result Unit error.ParseError) (out : trace.Trace) : Prop :=
  out.Valid ∧ log.tokens <+: out.tokens ∧
  ((r = .Err .TooLarge ∧ out.live.val = Usize.max) ∨
    (r = .Ok () ∧ out.tokens.map specToken = log.tokens.map specToken ++ xs))

private theorem push_last (log prior : trace.Trace) (tok : token.Token) (pre : List Token)
    (h : log.Valid) (ext : prior.tokens <+: log.tokens)
    (ht : log.tokens.map specToken = prior.tokens.map specToken ++ pre) :
    log.push tok ⦃ r out => Committed prior (pre ++ [specToken tok]) r out ⦄ := by
  apply WP.spec_mono (trace.Trace.trace_push_spec log tok h)
  rintro ⟨r, out⟩ (⟨rfl, rfl, large⟩ | ⟨rfl, hv, _, added⟩)
  · exact ⟨h, ext, .inl ⟨rfl, large⟩⟩
  · exact ⟨hv, ext.trans (by rw [added]; exact List.prefix_append ..),
      .inr ⟨rfl, by simp only [added, List.map_append, ht, List.append_assoc, List.map_singleton]⟩⟩

theorem push_spec (log : trace.Trace) (tok : token.Token) (h : log.Valid) :
    log.push tok ⦃ r out => Committed log [specToken tok] r out ⦄ :=
  push_last log log tok [] h (by simp) (by simp)

theorem Packet.commit_spec (p : Packet) (log : trace.Trace) (h : log.Valid) :
    p.commit log ⦃ r out => Committed log p.spec.tokens r out ⦄ := by
  rcases p with ⟨_ | star, raw⟩
  · exact push_spec log raw h
  unfold Packet.commit
  step with trace.Trace.trace_push_spec log star h as ⟨r, stage, hp⟩
  rcases hp with ⟨rfl, rfl, large⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨h, by simp, .inl ⟨rfl, large⟩⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact push_last stage log raw [specToken star] hv
      (by rw [ht]; exact List.prefix_append ..) (by simp [ht])

end seedbed_typescript.parser.reader
