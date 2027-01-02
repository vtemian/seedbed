import Spec.CSS.Selector.Pseudo

namespace Spec.CSS.Selector

inductive Subject where
  | real | generated | letter | search | backed | leaf
  deriving DecidableEq, Repr

def pseudoForm (role : Pseudo) (double functional realOnly : Bool) : Bool :=
  match role with
  | .ordinary | .action | .current => !double && !functional
  | .forgiving | .negation | .relational | .direction | .language | .nthChild | .nthType =>
    !double && functional
  | .generated | .firstLine | .firstLetter => !realOnly && !functional
  | .highlight => !realOnly && double && functional
  | .marker | .punctuation | .element | .searchText | .backed =>
    !realOnly && double && !functional

def follow (s : Subject) : Pseudo → Option Subject
  | .action | .forgiving | .negation => some s
  | .current => if s = .search then some s else none
  | .punctuation => if s = .letter then some .leaf else none
  | .marker => if s = .real ∨ s = .backed ∨ s = .generated then some .leaf else none
  | role =>
    if s = .real ∨ s = .backed then
      match role with
      | .generated => some .generated
      | .firstLetter => some .letter
      | .searchText => some .search
      | .backed => some .backed
      | .firstLine | .element | .highlight => some .leaf
      | _ => some s
    else none

def pseudoStep (s : Subject) (role : Pseudo) (double functional realOnly : Bool) : Option Subject :=
  if pseudoForm role double functional realOnly then follow s role else none

theorem pseudoStep_realOnly {role : Pseudo} {double functional : Bool} {s next : Subject}
    (h : pseudoStep s role double functional true = some next) : next = s := by
  unfold pseudoStep at h
  split at h
  next form =>
    cases role <;> simp [pseudoForm, follow] at form h <;> grind
  contradiction

example : pseudoStep .real .generated false false false = some .generated := by decide
example : pseudoStep .generated .generated true false false = none := by decide
example : pseudoStep .generated .marker true false false = some .leaf := by decide
example : pseudoStep .generated .marker true false true = none := by decide
example : pseudoStep .letter .punctuation true false false = some .leaf := by decide
example : pseudoStep .search .current false false false = some .search := by decide
example : pseudoStep .real .highlight true true true = none := by decide
example : pseudoStep .leaf .action false false false = some .leaf := by decide
example : pseudoStep .leaf .ordinary false false false = none := by decide

end Spec.CSS.Selector
