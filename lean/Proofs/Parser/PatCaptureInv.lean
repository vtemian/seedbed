import Proofs.Parser.PatCaptureBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem pt_body : (Spec.grammar st).body .pattern_capture_target = .choice ([] ++ [ptAlt]) := rfl

theorem pt_leftRec : (Spec.grammar st).leftRec .pattern_capture_target = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem pt_action (p q i : Nat) :
    (Spec.grammar st).action src toks .pattern_capture_target p q (.alt 0 (.seq [.empty, .tok i, .empty])) =
      .node (.name .Store (Spec.tokSpan toks i)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.patternCaptureTargetAction]

theorem pt_run (p n : Nat) :
    Spec.run (Spec.grammar st) src toks (n + 1) [] p .pattern_capture_target =
      (chainTo ([] : List (Option (Spec.Res Spec.Value))) 0 (cx st src toks p n ptAlt)).map
        (Spec.ruleRes (Spec.grammar st) src toks .pattern_capture_target p) :=
  chain_run st src toks .pattern_capture_target p [] ptAlt (pt_leftRec st) (pt_body st) n

theorem pt_inv (p q : Nat) (v : Spec.Node)
    (hs : SpecAns st src toks .pattern_capture_target p (.matched (.node v) q)) :
    q = p + 1 ∧ v = .name .Store (Spec.tokSpan toks p) := by
  obtain ⟨n₀, hn⟩ := hs
  have h := hn (n₀ + 1) (Nat.le_succ n₀)
  unfold Spec.parseRule at h
  rw [pt_run, cx_pt] at h
  by_cases h1 : Spec.softAt src toks p (Spec.Body.word "_") = true
  · simp [h1, chainTo, chooseNext, Spec.ruleRes, Spec.Res.outcome] at h
  by_cases h2 : Spec.kindAt toks p = some .Name
  · by_cases h3 : StopAt toks (p + 1)
    · simp [h1, h2, h3, chainTo, chooseNext, Spec.ruleRes, Spec.Res.outcome] at h
    · simp [h1, h2, h3, chainTo, chooseNext, Spec.ruleRes, Spec.Res.outcome, pt_action] at h
      exact ⟨h.2.symm, h.1.symm⟩
  · simp [h1, h2, chainTo, chooseNext, Spec.ruleRes, Spec.Res.outcome] at h

end

end seedbed_python.parser
