import Proofs.TypeScript.Parser.FullPost
import Proofs.TypeScript.Parser.Terminal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem full.push_node_spec {s t : full.Parser} {src : Source} {n : full.Node}
    {v : Full.Node} {tr : Initial.Derivation} (he : full.Extends s t)
    (h32 : U32.max < Usize.max) (hd : full.decodeNode src (full.decode src t.nodes.val) n = some v)
    (hs : v.span = specSpan n.span)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    full.Parser.push t n ⦃ r out =>
      full.NodePost src s r out (.hit v n.span.stop.val tr) ⦄ := by
  apply WP.spec_mono (full.Parser.push_spec _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hl⟩ | ⟨id, rfl, hi, _, hm, ht', hn⟩)
  · exact ⟨he, Or.inl hl⟩
  · have ext : full.Extends t out := by
      refine ⟨hm, ht' ▸ he.2.1, ?_, ?_⟩
      · rw [hn]
        exact List.prefix_append ..
      · simp [ht']
    refine ⟨he.trans ext, _, _, _, rfl, ⟨rfl, hs, ?_⟩, ?_⟩
    · rw [full.Means, hn, full.resolve_push src _ hi]
      exact hd
    · rw [ht']
      exact ht

namespace primary

theorem scanned_bounds {src : Source} {pos : Nat} {g : Goal} {m : Mode} {x : token.Token}
    (hi : Initial.scan src pos g m = .ok (specToken x)) :
    x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length := by
  have hb := (Initial.scan_valid hi).1
  refine ⟨?_, hb.1.bounds.2⟩
  have hh := hb.2.2
  change (specToken x).span.start ≤ (specToken x).span.stop
  split at hh
  · simp only [hh, Nat.le_refl]
  · exact hh.le

theorem record_spec {s : full.Parser} {src : Source} {x : token.Token}
    {v : Full.Node} {c : full.Context} {k : full.Kind} {marks : List Initial.Mark}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hd : full.decodeNode src (full.decode src s.nodes.val) ⟨x.span, c, k⟩ = some v)
    (hs : v.span = specSpan x.span)
    (quiet : Initial.Derivation.observed ⟨[specToken x], marks⟩ =
      Full.HintReport.atom (specToken x) := by rfl) :
    record s c x k ⦃ r out => full.NodePost src s r out
      (.hit v x.span.stop.val ⟨[specToken x], marks⟩) ⦄ := by
  unfold primary.record
  step with trace.Trace.push_entries s.log x h as ⟨r, log, ht⟩
  rcases ht with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, Or.inr (hl ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    refine full.push_node_spec ⟨rfl, hv, by simp, ?_⟩ h32 hd hs ?_
    · change s.log.entries <+: log.entries
      rw [ht]
      exact List.prefix_append ..
    · rw [quiet, ht, trace.view_blank]

end primary
end seedbed_typescript.parser
