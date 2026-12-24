import Spec.TypeScript.Full.CheckSlots
import Spec.TypeScript.Full.DeclarationBare
import Spec.TypeScript.Full.ClassBare
import Spec.TypeScript.Full.TypeMemberRun

namespace Spec.TypeScript.Full.CheckView

def namedField (k : Kind) : Bool := k == .methodDeclaration || k == .propertyDeclaration

structure Decorated (ms : Initial.Items Node) (base outer : Node) : Prop where
  kind : outer.kind = base.kind
  flags : outer.flags = base.flags
  values : fields outer = ⟨"modifiers", .many (some ms)⟩ :: (fields base).tail

theorem declarationRows {base : Node} (ms : Initial.Items Node)
    (bare : bareDeclaration base = true) :
    Decorated ms base (declarationModifiers ms base) := by
  obtain ⟨_, k, fs, _⟩ := base
  cases k <;> try contradiction
  all_goals cases fs; exact ⟨rfl, rfl, rfl⟩

theorem memberRows {base : Node} (ms : Initial.Items Node) (bare : bareMember base = true) :
    Decorated ms base (applyMemberModifiers ms base) := by
  obtain ⟨_, k, fs, _⟩ := base
  cases k <;> try contradiction
  all_goals cases fs; exact ⟨rfl, rfl, rfl⟩

theorem classRows {base : Node} (ms : Initial.Items Node)
    (bare : bareClassElement base = true) :
    Decorated (styledModifiers ms ((ms.values.any (fun n => n.kind == .declareKeyword)) &&
      namedField base.kind)) base (applyClassModifiers ms base) := by
  obtain ⟨_, k, fs, _⟩ := base
  cases k <;> try contradiction
  all_goals
    cases fs
    constructor
    · rfl
    · rfl
    · cases h : ms.values.any (fun n => n.kind == .declareKeyword) <;>
        simp only [applyClassModifiers, applyMemberModifiers, classNamedModifiers, styledModifiers,
          namedField, Node.kind, h, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte] <;> rfl

theorem decorated_index {base outer : Node} {ms : Initial.Items Node}
    (d : Decorated ms base outer) (j : Nat) (ne : j ≠ 0) :
    (fields outer)[j]? = (fields base)[j]? := by
  rw [d.values]
  cases j with
  | zero => contradiction
  | succ j => cases fields base <;> simp

end Spec.TypeScript.Full.CheckView
