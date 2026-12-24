import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.TerminatorStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

namespace terminator

def decode : Terminator → Initial.Terminator
  | .Written span => .written (specSpan span)
  | .Inserted pos why => .inserted pos.val (match why with
    | .Eof => .eof
    | .CloseBrace => .closeBrace
    | .LineBreak => .lineBreak
    | .DoWhile => .doWhile)

def TermRel (_ : full.Parser) (x : Terminator) (v : Initial.Terminator) (stop : Nat) : Prop :=
  v = decode x ∧ stop = v.stop

abbrev TermPost := full.Post TermRel

theorem written_spec {s : full.Parser} {x : token.Token} {marks : List Initial.Mark}
    (h : s.log.Valid)
    (quiet : Initial.Derivation.observed ⟨[], marks⟩ = Full.HintReport.empty := by rfl) :
    written s x ⦃ r out => TermPost s r out
      (.hit (.written (specSpan x.span)) x.span.stop.val ⟨[specToken x], marks⟩) ⦄ := by
  unfold written
  step with trace.Trace.push_entries s.log x h as ⟨r, log, ht⟩
  rcases ht with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, Or.inr (hl ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨⟨rfl, hv, by simp, ?_⟩, _, _, _, rfl, ⟨rfl, rfl⟩, ?_⟩
    · change s.log.entries <+: log.entries
      rw [ht]
      exact List.prefix_append ..
    · simp [ht, quiet]

end terminator
end seedbed_typescript.parser
