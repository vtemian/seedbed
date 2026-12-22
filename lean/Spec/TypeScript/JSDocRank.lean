import Spec.TypeScript.Rank
import Spec.TypeScript.JSDocRead

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α : Type}

private theorem advances_jsdocToken (d : Ranks) (entry : Nat) (goal : Goal) (a : Form Out r Token) :
    advances d (jsdocToken entry goal a) = advances d a := by
  unfold jsdocToken
  split <;> rfl

private theorem advances_jsdoc (d : Ranks) (entry : Nat) (a : Form Out r α) :
    advances d (a.jsdoc entry) = advances d a := by
  induction a <;> simp only [Form.jsdoc, jsdocProbe, advances_jsdocToken, advances, *]

theorem advances_inJSDoc (d : Ranks) (entry : Option Nat) (a : Form Out r α) :
    advances d (a.inJSDoc entry) = advances d a := by
  cases entry with
  | none => rfl
  | some p => exact advances_jsdoc d p a

private theorem guarded_jsdocToken (d : Ranks) (g : Grammar Out) (after : Bool)
    (entry : Nat) (goal : Goal) (a : Form Out r Token) :
    guarded d g after (jsdocToken entry goal a) = guarded d g after a := by
  unfold jsdocToken
  split <;> cases after <;> rfl

private theorem guarded_jsdocProbe (d : Ranks) (g : Grammar Out) (after : Bool)
    (entry : Nat) (a : Form Out r α) :
    guarded d g after (jsdocProbe entry a) = guarded d g after a := by
  cases after <;> rfl

theorem guarded_inJSDoc (d : Ranks) (g : Grammar Out) (after : Bool) (entry : Option Nat)
    (a : Form Out r α) : guarded d g after (a.inJSDoc entry) = guarded d g after a := by
  cases entry with
  | none => rfl
  | some p =>
    change guarded d g after (a.jsdoc p) = guarded d g after a
    induction a generalizing after <;>
      simp only [Form.jsdoc, guarded_jsdocToken, guarded_jsdocProbe, guarded, advances_jsdoc, *]

end Spec.TypeScript.Initial
