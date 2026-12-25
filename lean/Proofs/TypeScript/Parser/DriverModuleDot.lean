import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverModuleWord
import Proofs.TypeScript.Parser.FullEntityFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_path

open Spec.TypeScript

theorem part_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    part src s q ⦃ r out => full.NodePost src.spec s r out
      (Full.moduleDotReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  rw [part, Full.moduleDotReply, hm]
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok dot =>
    simp only [kind_ne, Std.bind_ok, specScan,
      show (specToken dot).kind = specTokenKind dot.kind by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases hk : specTokenKind dot.kind = .dot
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step with reader.scan_doc_spec src dot.span.stop .Normal s.mode as ⟨peek, hn⟩
    simp only [specGoal] at hn
    rw [show (specToken dot).span.stop = dot.span.stop.val by rfl, ← hn]
    cases peek with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      simp only [kind_eq, Std.bind_ok, specScan, decide_eq_true_eq,
        show (specToken x).kind = specTokenKind x.kind by rfl,
        show specTokenKind .Less = .less by rfl]
      by_cases ht : specTokenKind x.kind = .less
      · simp only [ite_eq_left ht, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_right ht]
      step with trace.Trace.push_entries s.log dot h as ⟨r, l, hl⟩
      rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, tokens⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply WP.spec_mono (right_spec src {s with log := l} {q with pos := dot.span.stop}
        ctx hm hc hv h32 x)
      rintro ⟨_, _⟩ post
      exact named.segment_post .module_reference q.pos.val hv tokens
        (Full.moduleRight_committed _) post

theorem finish_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (head : full.Parsed) (node : Full.Node) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (rel : full.NodeRel src.spec s head node head.span.stop.val) :
    entity.read_finish_entity src s head ⦃ r out => full.AtPost src.spec s r out
      (Full.modulePathEnd src.spec ctx head.span.stop.val node) ⦄ := by
  unfold entity.read_finish_entity Full.modulePathEnd
  step with reader.scan_doc_spec src head.span.stop .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal] at hi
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

end seedbed_typescript.parser.driver.module_path
