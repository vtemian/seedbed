import Spec.TypeScript.Full.CheckGenericRank
import Spec.TypeScript.Full.CheckChoiceHeritageCheck
import Spec.TypeScript.Full.CheckChoiceDecoratorCheck

namespace Spec.TypeScript.Full.HeritageCheck

def active : CheckMask
  | .heritage_check, _ | .decorator_check, _ => true
  | r, label => GenericCheck.active r label

def classes : CheckSegment :=
  (CheckSegment.ofGroup ChoiceHeritageCheck.group ChoiceHeritageCheck.registered
    ChoiceHeritageCheck.independent).append
    (.ofGroup ChoiceDecoratorCheck.group ChoiceDecoratorCheck.registered
      ChoiceDecoratorCheck.independent)

def all : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (SignatureCheck.signatures.append (MethodCheck.methods.append
      (classes.append (GenericCheck.generics.append
        ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
          (.ofMask IndexCheck.active IndexCheck.independent))))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    OperatorCheck.entries ++ (SignatureCheck.signatures.entries ++
      (MethodCheck.methods.entries ++ (classes.entries ++
        (GenericCheck.generics.entries ++ (TupleCheck.group ++ rankedChecks IndexCheck.active))))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, SignatureCheck.part, CheckSegment.ofMask]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.HeritageCheck
