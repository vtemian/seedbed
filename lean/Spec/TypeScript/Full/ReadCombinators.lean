import Spec.TypeScript.Full.ReadRun
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Lookahead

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

theorem eval_ref (s : Rule) :
    eval (owner := r) entry src call ctx pos (.ref s) = call s ctx pos := by rw [eval]

theorem eval_cut (a : Form Out r α) :
    eval entry src call ctx pos (.cut a) = cutReply pos (eval entry src call ctx pos a) := by
  rw [eval]
  rfl

theorem eval_many (a : Form Out r α) :
    eval entry src call ctx pos (.many a) =
      gather (fun q => eval entry src call ctx q a) pos (src.length - pos + 1) := by rw [eval]

theorem eval_opt (a : Form Out r α) :
    eval entry src call ctx pos (opt a) = optReply pos (eval entry src call ctx pos a) := by
  unfold opt
  rw [eval, eval]
  cases eval entry src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem eval_here : eval (owner := r) entry src call ctx pos .here = .hit pos pos {} := by rw [eval]

theorem eval_look (a : Form Out r α) :
    eval entry src call ctx pos (.look a) = lookReply pos (eval entry src call ctx pos a) := by
  rw [eval]
  cases eval entry src call ctx pos a <;> rfl

theorem eval_negative (a : Form Out r α) :
    eval entry src call ctx pos (.negative a) = negativeReply pos (eval entry src call ctx pos a) := by
  rw [Form.negative, eval, eval, eval_opt, eval_look]
  cases eval entry src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

end Spec.TypeScript.Initial.Doc
