import Spec.TypeScript.Full.CheckMethodRank
import Spec.TypeScript.Full.CheckChoiceGenericParameter
import Spec.TypeScript.Full.CheckChoiceReservedTypeName
import Spec.TypeScript.Full.CheckChoiceAngleList

namespace Spec.TypeScript.Full.GenericCheck

def active : CheckMask
  | .generic_parameter, _ | .reserved_type_name, _ | .angle_list, _ => true
  | r, label => MethodCheck.active r label

def generics : CheckSegment :=
  ((CheckSegment.ofGroup ChoiceGenericParameter.group ChoiceGenericParameter.registered
    ChoiceGenericParameter.independent).append
    (.ofGroup ChoiceReservedTypeName.group ChoiceReservedTypeName.registered
      ChoiceReservedTypeName.independent)).append
    (.ofGroup ChoiceAngleList.group ChoiceAngleList.registered ChoiceAngleList.independent)

def all : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (SignatureCheck.signatures.append (MethodCheck.methods.append (generics.append
      ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
        (.ofMask IndexCheck.active IndexCheck.independent)))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    OperatorCheck.entries ++ (SignatureCheck.signatures.entries ++
      (MethodCheck.methods.entries ++
        (generics.entries ++ (TupleCheck.group ++ rankedChecks IndexCheck.active)))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, SignatureCheck.part, CheckSegment.ofMask]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.GenericCheck
