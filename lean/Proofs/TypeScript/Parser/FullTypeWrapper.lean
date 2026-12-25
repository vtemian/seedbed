import Proofs.TypeScript.Parser.ParserProbe
import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.LiteralTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.literal_type

open Spec.TypeScript

theorem number_ahead_spec (src : Slice U8) (pos : Usize) :
    number_ahead src pos ⦃ r => r = Initial.numberAhead (specSource src) pos.val ⦄ := by
  unfold number_ahead Initial.numberAhead
  step as ⟨leading, hl⟩
  simp only [Initial.scanLeading, show Goal.normal ≠ .jsxChild by decide, ↓reduceIte, ← hl]
  cases leading with
  | Err e => rw [WP.spec_ok]; rfl
  | Ok p =>
    obtain ⟨_, start⟩ := p
    simp only [specLex, scanner.trivia.specLeading]
    step as ⟨byte, hb⟩
    rw [← hb]
    cases byte with
    | none => rw [WP.spec_ok]; rfl
    | some first => exact scanner.number_lead_spec src first

theorem read_number_ahead_spec (src : reader.Input) [src.Fresh] (pos : Usize) (mode : token.Mode) :
    read_number_ahead src pos mode ⦃ r => r = Initial.numberAhead src.spec.bytes
      (Full.Read.probe src.spec pos.val (specMode mode)) ⦄ := by
  unfold read_number_ahead
  step with reader.probe_spec src pos mode as ⟨after, ha⟩
  rw [← ha]
  exact number_ahead_spec src.src after

theorem literal_wrapper_spec {src : Source} {s t : full.Parser} {ctx : Initial.Context}
    {child : full.Parsed} {v : Full.Node} {stop : Nat} {tr : Initial.Derivation}
    (rel : full.NodeRel src t child v stop) (grow : full.Extends s t)
    (h32 : U32.max < Usize.max)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    literal_wrapper t (full.project ctx) child ⦃ r out => full.NodePost src s r out
      (.hit (Full.Node.inContext ctx v.span .literalType (.child v .nil)) stop tr) ⦄ := by
  obtain ⟨rfl, hv, id⟩ := rel
  have bounds := id.bounds
  rw [hv] at bounds
  change child.span.start.val ≤ child.span.stop.val ∧ child.span.stop.val ≤ src.length at bounds
  unfold literal_wrapper
  unfold full.Means at id
  refine full.push_node_spec grow h32 ?_ hv tokens
  rw [full.decodeNode, ite_eq_left bounds]
  simp [id, hv, Full.Node.inContext, full.fullFlags_project]

end seedbed_typescript.parser.literal_type
