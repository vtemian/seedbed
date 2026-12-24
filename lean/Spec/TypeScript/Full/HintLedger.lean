import Spec.TypeScript.Full.HintReport

namespace Spec.TypeScript

namespace Full.HintReport

instance : Append HintReport where
  append := HintReport.append

def empty : HintReport := bare []

@[simp] theorem empty_append (a : HintReport) : empty ++ a = a := rfl

@[simp] theorem append_empty (a : HintReport) : a ++ empty = a := by
  change append a empty = a
  simp [append, empty, bare]

@[simp] theorem assoc (a b c : HintReport) : (a ++ b) ++ c = a ++ (b ++ c) :=
  append_assoc a b c

theorem mark_right (a b : HintReport) (r : Rule) (stop : Nat) :
    mark r stop (a ++ b) = a ++ mark r stop b := mark_append a b r stop

end Full.HintReport

namespace Initial.Derivation

def observed (d : Derivation) := Full.HintReport.ofTrace d

@[simp] theorem observed_empty : observed {} = Full.HintReport.empty := rfl

@[simp] theorem observed_append (a b : Derivation) :
    (a.append b).observed = a.observed ++ b.observed := Full.HintReport.ofTrace_append a b

theorem observed_tag (d : Derivation) (owner : Rule) (label : String) (start stop : Nat) :
    observed {d with marks := ⟨owner, label, start, stop⟩ :: d.marks} =
      Full.HintReport.mark owner stop d.observed :=
  Full.HintReport.ofTrace_tag d owner label start stop

theorem observed_quiet (d : Derivation) (owner : Rule) (label : String) (start stop : Nat)
    (left : owner ≠ .left_hand_side) (imported : owner ≠ .import_type) :
    observed {d with marks := ⟨owner, label, start, stop⟩ :: d.marks} = d.observed :=
  Full.HintReport.ordinary d owner label start stop left imported

end Initial.Derivation

end Spec.TypeScript
