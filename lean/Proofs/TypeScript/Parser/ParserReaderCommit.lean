import Proofs.TypeScript.Parser.ParserReader
import Proofs.TypeScript.Parser.FullHintExpansion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def Committed (log : trace.Trace) (xs : Full.HintReport)
    (r : core.result.Result Unit error.ParseError) (out : trace.Trace) : Prop :=
  out.Valid ∧ log.entries <+: out.entries ∧
  ((r = .Err .TooLarge ∧ out.live.val = Usize.max) ∨
    (r = .Ok () ∧ out.observed = log.observed ++ xs))

private theorem push_last (log prior : trace.Trace) (slot : trace.Slot) (pre : Full.HintReport)
    (h : log.Valid) (openSlot : slot.boundary = false) (ext : prior.entries <+: log.entries)
    (ht : log.observed = prior.observed ++ pre) :
    log.push_slot slot ⦃ r out => Committed prior (pre ++ trace.report [slot]) r out ⦄ := by
  apply WP.spec_mono (trace.Trace.push_slot_spec log slot h)
  rintro ⟨r, out⟩ (⟨rfl, rfl, large⟩ | ⟨rfl, hv, _, added⟩)
  · exact ⟨h, ext, .inl ⟨rfl, large⟩⟩
  · refine ⟨hv, ext.trans (by rw [added]; exact List.prefix_append ..), .inr ⟨rfl, ?_⟩⟩
    rw [trace.Trace.observed, added, trace.view_push _ _ openSlot, ← trace.Trace.observed,
      ht, trace.View.assoc]

theorem push_slot (log : trace.Trace) (slot : trace.Slot) (h : log.Valid)
    (openSlot : slot.boundary = false) :
    log.push_slot slot ⦃ r out => Committed log (trace.report [slot]) r out ⦄ :=
  push_last log log slot Full.HintReport.empty h openSlot (by simp) (by simp)

theorem Packet.commit_spec {src : Source} {m : Mode} (p : Packet) (log : trace.Trace)
    (x : trace.Slot) (h : log.Valid) (openSlot : x.boundary = false)
    (stable : Initial.Doc.Stable src m (specToken x.token))
    (eq : p.spec.tokens = Initial.Doc.expandToken src m (specToken x.token)) :
    p.commit log (x.left, x.imported) ⦃ r out => Committed log (trace.physical src m [x]) r out ⦄ := by
  have raw : Initial.Doc.expandToken src m (specToken x.token) =
      p.spec.star.toList ++ [specToken p.raw] := eq.symm
  rw [trace.physical_packet stable raw]
  rcases p with ⟨_ | star, item⟩
  · have step := push_slot log (trace.carry x item) h openSlot
    simp only [trace.carry, openSlot] at step ⊢
    exact step
  unfold Packet.commit
  step with trace.Trace.push_entries log star h as ⟨r, stage, hp⟩
  rcases hp with ⟨rfl, rfl, large⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨h, by simp, .inl ⟨rfl, large⟩⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    simpa only [Packet.spec, trace.carry, openSlot, Option.map_some, Option.toList_some] using
      push_last stage log (trace.carry x item) (Full.HintReport.bare [specToken star]) hv
        openSlot (by rw [ht]; exact List.prefix_append ..) (trace.Trace.observed_push ht)

end seedbed_typescript.parser.reader
