import Proofs.TypeScript.Parser.DriverNamespaceWrap
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_space

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {lead : Token × Full.Node} {names : List Full.Node} {first : Initial.Derivation}

theorem Ready.block_spec [src.Fresh] (h : Ready src s t head ctx lead names first) :
    block src t head ⦃ next => Goal src s head (Initial.prependReply first
      (Full.namespaceFinish src.spec ctx head.pos.val (read src head)
        head.ns lead names)) next t ⦄ := by
  rw [block, Full.namespaceFinish]
  apply WP.spec_bind (reader.scan_doc_spec src head.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    case neg =>
      simp only [ite_eq_right brace, ↓reduceIte, failed]
      erw [WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    simp only [ite_eq_left brace, Bool.false_eq_true, ↓reduceIte]
    erw [WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t {head.lead.q with pos := head.pos} (.Node .ModuleBlock)
        ctx rfl h.mode h.context h.ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue src.spec) t r u
      (read src head .module_block ctx head.pos.val) at post
    obtain ⟨more, result⟩ := post
    have grow := h.ext.trans more
    rw [driver.resume, resume_module]
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [after_block, h.start.saved]
        exact pending_spec h.log grow (by rw [result.2]; rfl)
      | Parse e =>
        cases e <;> simp only [after_block, failed, Std.bind_ok] <;> erw [WP.spec_ok]
        all_goals
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case Miss => rw [result.2]; rfl
        case TooLarge => exact result
        all_goals rw [result]; rfl
    | Ok value =>
      obtain ⟨body, _, tr, hit, ⟨p, rfl, rfl, sp, means⟩, seen⟩ := result
      have lo := Full.Read.run_hit_le hit
      rw [hit, after_block]
      simpa only [Initial.cutReply, Initial.bindReply, Initial.prependReply,
          Initial.Derivation.append, List.append_nil] using
        h.finish_spec u more tr seen p body ⟨rfl, sp, means⟩ lo

end seedbed_typescript.parser.driver.named_space
