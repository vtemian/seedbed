import Proofs.TypeScript.Parser.DriverProbeAnnotation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {tr : Initial.Derivation}

theorem Loop.question_spec (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterQuestion (specSource src) (runAt src head) ctx pos.val)) :
    question src t head pos ⦃ k u => Goal src head post k u ⦄ := by
  unfold question
  unfold Full.probeParameterQuestion Full.probeOptionalToken at eq
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← l.mode ext] at hs
  rw [← hs] at eq
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact l.onError ext (by intro bad; cases bad) (by rw [eq]; rfl)
  | Ok x =>
    simp only [specScan] at eq
    simp only [kind_ne, Std.bind_ok, show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .Question = .question by rfl]
    by_cases mark : (specToken x).kind = .question
    case neg =>
      simp only [ite_eq_right mark, ↓reduceIte]
      simp only [ite_eq_right mark, Full.probePrepend_empty] at eq
      exact l.annotation_spec ext ht pos eq
    simp only [ite_eq_left mark, Bool.false_eq_true, ↓reduceIte]
    simp only [ite_eq_left mark, Full.prependReply_append] at eq
    step with trace.Trace.trace_push_spec t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact l.large ext hmax
    have grow := ext.trans (full.Extends.append_log (s := t) hv tokens)
    exact l.annotation_spec grow (tr := tr.append {tokens := [specToken x]})
      (by simp [groups.recorded, Initial.Derivation.append, tokens, ht]) x.span.stop eq

end seedbed_typescript.parser.driver.parameter_probe
