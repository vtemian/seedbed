import Spec.TypeScript.Combinators

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α β : Type}

def Form.negative (a : Form Out r α) : Form Out r Unit :=
  .map (fun _ => ()) (.guard (fun _ found => found.isNone) (opt (.look a)))

def lookReply (pos : Nat) : Reply α → Reply Unit
  | .fail reason => .fail reason.speculate
  | .hit .. => .hit () pos {}

def negativeReply (pos : Nat) : Reply α → Reply Unit
  | .fail .miss | .fail (.lexical _) | .fail (.syntaxError _) => .hit () pos {}
  | .fail reason => .fail reason
  | .hit .. => .fail .miss

variable (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)

theorem eval_look (a : Form Out r α) :
    eval src call ctx pos (.look a) = lookReply pos (eval src call ctx pos a) := by
  rw [eval]
  cases eval src call ctx pos a <;> rfl

theorem eval_negative (a : Form Out r α) :
    eval src call ctx pos (.negative a) = negativeReply pos (eval src call ctx pos a) := by
  rw [Form.negative, eval, eval, eval_opt, eval_look]
  cases eval src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem negative_iff (a : Form Out r α) :
    eval src call ctx pos (.negative a) = .hit () pos {} ↔
      eval src call ctx pos (.look a) = .fail .miss := by
  rw [eval_negative, eval_look]
  cases eval src call ctx pos a with
  | hit => simp [negativeReply, lookReply]
  | fail reason => cases reason <;> simp [negativeReply, lookReply, Failure.speculate]

theorem look_iff (a : Form Out r α) :
    eval src call ctx pos (.look a) = .hit () pos {} ↔
      ∃ value next trace, eval src call ctx pos a = .hit value next trace := by
  rw [eval_look]
  cases eval src call ctx pos a <;> simp [lookReply]

theorem eval_double_negative (a : Form Out r α) :
    eval src call ctx pos (.negative (.negative a)) = eval src call ctx pos (.look a) := by
  rw [eval_negative, eval_negative, eval_look]
  cases eval src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem negative_continue (a : Form Out r α) (b : Form Out r β)
    (miss : eval src call ctx pos (.look a) = .fail .miss) :
    eval src call ctx pos (.map Prod.snd (.seq (.negative a) b)) = eval src call ctx pos b := by
  rw [eval, eval, (negative_iff src call ctx pos a).mpr miss]
  dsimp only
  cases eval src call ctx pos b <;> rfl

end Spec.TypeScript.Initial
