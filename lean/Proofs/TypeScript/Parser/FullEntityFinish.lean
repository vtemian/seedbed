import Proofs.TypeScript.Parser.FullQualified
import Spec.TypeScript.Full.ReadEntityRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.entity

open Spec.TypeScript

theorem qualify_spec {src : Source} {s t : full.Parser} {left right : full.Parsed}
    {a b : Full.Node} {tr : Initial.Derivation} (ctx : Initial.Context)
    (ext : full.Extends s t) (h32 : U32.max < Usize.max)
    (ha : full.NodeRel src t left a left.span.stop.val)
    (hb : full.NodeRel src t right b right.span.stop.val)
    (le : left.span.stop.val ≤ right.span.stop.val)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    qualify t (full.project ctx) left right ⦃ r out => full.NodePost src s r out
      (.hit (Full.Node.qualify ctx a b) right.span.stop.val tr) ⦄ := by
  have lo : left.span.start.val ≤ left.span.stop.val := by
    simpa only [ha.2.1, specSpan] using ha.2.2.bounds.1
  have hi : right.span.stop.val ≤ src.length := by
    simpa only [hb.2.1, specSpan] using hb.2.2.bounds.2
  have first := ha.2.2
  have last := hb.2.2
  unfold full.Means at first last
  simp only [qualify, Full.Node.qualify, ha.2.1, hb.2.1]
  refine full.push_node_spec ext h32 ?_ rfl tokens
  rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_trans lo le) hi)]
  simp only [first, last]
  rfl

theorem read_finish_entity_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (head : full.Parsed) (node : Full.Node) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (rel : full.NodeRel (specSource src.src) s head node head.span.stop.val) :
    read_finish_entity src s head ⦃ r out => full.AtPost (specSource src.src) s r out
      (Full.Read.entityFinish src.spec ctx head.span.stop.val node) ⦄ := by
  unfold read_finish_entity Full.Read.entityFinish
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases hd : specTokenKind x.kind = .dot
    case neg =>
      simp only [ite_eq_right hd, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rel⟩, by simp⟩
    simp only [ite_eq_left hd]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      have ext := full.Extends.append_log (s := s) hv ht
      exact ⟨ext, _, _, _, rfl, ⟨rfl, rel.grow ext⟩, by simp [ht]⟩

end seedbed_typescript.parser.entity
