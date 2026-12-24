import Spec.TypeScript.Full.CheckSignatureRank
import Spec.TypeScript.Full.CheckChoiceConstructorCheck
import Spec.TypeScript.Full.CheckChoiceMethodCheck
import Spec.TypeScript.Full.CheckChoiceGeneratorCheck

namespace Spec.TypeScript.Full.MethodCheck

def active : CheckMask
  | .constructor_check, _ | .method_check, _ | .generator_check, _ => true
  | r, label => SignatureCheck.active r label

def methods : CheckSegment :=
  ((CheckSegment.ofGroup ChoiceConstructorCheck.group ChoiceConstructorCheck.registered
    ChoiceConstructorCheck.independent).append
    (.ofGroup ChoiceMethodCheck.group ChoiceMethodCheck.registered
      ChoiceMethodCheck.independent)).append
    (.ofGroup ChoiceGeneratorCheck.group ChoiceGeneratorCheck.registered
      ChoiceGeneratorCheck.independent)

def all : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (SignatureCheck.signatures.append (methods.append
      ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
        (.ofMask IndexCheck.active IndexCheck.independent))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    OperatorCheck.entries ++ (SignatureCheck.signatures.entries ++
      (methods.entries ++ (TupleCheck.group ++ rankedChecks IndexCheck.active))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, SignatureCheck.part, CheckSegment.ofMask]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.MethodCheck
