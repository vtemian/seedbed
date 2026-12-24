import Spec.TypeScript.Full.ReadRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r owner : Rule} {α β : Type} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos : Nat}

theorem eval_tag (label : Spec.TypeScript.Alternative r) (a : Form Out r α) :
    eval entry src call ctx pos (.tag label a) =
      if enabled r label ctx then markReply r label.val pos (eval entry src call ctx pos a)
      else .fail .miss := by
  rw [eval]
  split <;> rfl

theorem eval_choice (a b : Form Out r α) :
    eval entry src call ctx pos (.choice a b) =
      choiceReply (eval entry src call ctx pos a) (eval entry src call ctx pos b) := by
  rw [eval]
  rfl

theorem eval_mapWithContext (build : Context → α → β) (a : Form Out owner α) :
    eval entry src call ctx pos (.mapWithContext build a) =
      match eval entry src call ctx pos a with
      | .fail reason => .fail reason
      | .hit value next trace => .hit (build ctx value) next trace := by
  simp only [Form.mapWithContext, eval]
  cases eval entry src call ctx pos a <;> rfl

end Spec.TypeScript.Initial.Doc
