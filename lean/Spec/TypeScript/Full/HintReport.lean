import Spec.TypeScript.Full.ImportHints

namespace Spec.TypeScript.Full

open Initial

structure HintReport where
  tokens : List Token
  left : Nat → Bool
  imported : Bool

namespace HintReport

def bare (tokens : List Token) : HintReport := ⟨tokens, fun _ => false, false⟩

def append (a b : HintReport) : HintReport :=
  ⟨a.tokens ++ b.tokens, fun p => a.left p || b.left p, a.imported || b.imported⟩

def ofTrace (tr : Derivation) : HintReport :=
  ⟨tr.tokens, fun p => tr.marks.any (fun m => m.rule == .left_hand_side && m.stop == p),
    tr.marks.any (fun m => m.rule == .import_type)⟩

def mark (r : Rule) (stop : Nat) (a : HintReport) : HintReport :=
  ⟨a.tokens, fun p => (r == .left_hand_side && stop == p) || a.left p,
    r == .import_type || a.imported⟩

@[simp] theorem ofTrace_append (a b : Derivation) :
    ofTrace (a.append b) = append (ofTrace a) (ofTrace b) := by
  simp [ofTrace, Derivation.append, append]

@[simp] theorem ofTrace_bare (tokens : List Token) :
    ofTrace ⟨tokens, []⟩ = bare tokens := rfl

theorem ofTrace_tag (tr : Derivation) (r : Rule) (label : String) (start stop : Nat) :
    ofTrace {tr with marks := ⟨r, label, start, stop⟩ :: tr.marks} =
      mark r stop (ofTrace tr) := by
  simp [ofTrace, mark]

theorem ordinary (tr : Derivation) (r : Rule) (label : String) (start stop : Nat)
    (left : r ≠ .left_hand_side) (imported : r ≠ .import_type) :
    ofTrace {tr with marks := ⟨r, label, start, stop⟩ :: tr.marks} = ofTrace tr := by
  rw [ofTrace_tag]
  simp [mark, show (r == .left_hand_side) = false by simpa using left,
    show (r == .import_type) = false by simpa using imported]

theorem append_assoc (a b c : HintReport) :
    append (append a b) c = append a (append b c) := by
  simp [append, Bool.or_assoc]

private theorem left_or (a b c : Bool) : (a || (b || c)) = (b || (a || c)) := by
  cases a <;> cases b <;> rfl

theorem mark_append (a b : HintReport) (r : Rule) (stop : Nat) :
    mark r stop (append a b) = append a (mark r stop b) := by
  simp only [mark, append]
  rw [left_or (r == .import_type)]
  congr 1
  funext p
  exact left_or _ _ _

theorem mark_quiet (a : HintReport) (r : Rule) (stop : Nat)
    (left : r ≠ .left_hand_side) (imported : r ≠ .import_type) :
    mark r stop a = a := by
  simp [mark, show (r == .left_hand_side) = false by simpa using left,
    show (r == .import_type) = false by simpa using imported]

end HintReport

end Spec.TypeScript.Full
