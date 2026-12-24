import Spec.TypeScript.Full.CheckHeritageRank
import Spec.TypeScript.Full.CheckChoiceTypeContext
import Spec.TypeScript.Full.CheckChoicePredicateCheck
import Spec.TypeScript.Full.CheckChoiceTypeOperatorCheck
import Spec.TypeScript.Full.CheckJSDocRank

namespace Spec.TypeScript.Full.TypeCheck

def active : CheckMask
  | .type_context, _ | .predicate_check, _ | .type_operator_check, _ => true
  | .jsdoc_type_check, _ => true
  | r, label => HeritageCheck.active r label

def context : CheckSegment :=
  (CheckSegment.ofGroup ChoiceTypeContext.group ChoiceTypeContext.registered
    ChoiceTypeContext.independent).append
    (.ofGroup ChoicePredicateCheck.group ChoicePredicateCheck.registered
      ChoicePredicateCheck.independent)

def tail : CheckSegment :=
  context.append ((SignatureCheck.part _ _ IndexCheck.ranked IndexCheck.independent).append
    ((CheckSegment.ofGroup ChoiceTypeOperatorCheck.group ChoiceTypeOperatorCheck.registered
      ChoiceTypeOperatorCheck.independent).append
      (JSDocCheck.segment.append (.ofMask DialectCheck.active DialectCheck.independent))))

def all : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (SignatureCheck.signatures.append (MethodCheck.methods.append
      (HeritageCheck.classes.append (GenericCheck.generics.append
        ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append tail)))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem tail_entries : tail.entries =
    context.entries ++ (IndexCheck.ranks ++
      (ChoiceTypeOperatorCheck.group.entries ++
        (JSDocCheck.entries ++ rankedChecks DialectCheck.active))) := by
  simp only [tail, CheckSegment.append, SignatureCheck.part, CheckSegment.ofGroup,
    JSDocCheck.segment, CheckSegment.ofMask]

theorem ranked : rankedChecks active =
    OperatorCheck.entries ++ (SignatureCheck.signatures.entries ++
      (MethodCheck.methods.entries ++ (HeritageCheck.classes.entries ++
        (GenericCheck.generics.entries ++ (TupleCheck.group ++ tail.entries))))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, SignatureCheck.part]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.TypeCheck
