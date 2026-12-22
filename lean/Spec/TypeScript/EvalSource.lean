import Spec.TypeScript.Hits

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α : Type}

def Form.validateSource (issue : Source → Context → α → Option Nat) (body : Form Out r α) :
    Form Out r α :=
  .map Prod.snd (.validate (fun ctx (src, value) => issue src ctx value) (.seq .source body))

variable {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {body : Form Out r α} {issue : Source → Context → α → Option Nat} {x : α}

theorem eval_source : eval (owner := r) src call ctx pos .source = .hit src pos {} := by rw [eval]

theorem eval_validateSource :
    eval src call ctx pos (.validateSource issue body) =
      eval src call ctx pos (.validate (issue src) body) := by
  unfold Form.validateSource
  rw [eval_map, eval, eval_seq, eval_source, bindReply_pure, eval]
  cases eval src call ctx pos body with
  | fail => rfl
  | hit v q trace =>
    cases h : issue src ctx v <;> simp [h, bindReply, Derivation.append]

theorem eval_validateSource_hit :
    eval src call ctx pos (.validateSource issue body) = .hit x stop tr ↔
      eval src call ctx pos body = .hit x stop tr ∧ issue src ctx x = none := by
  rw [eval_validateSource, eval_validate_hit]

theorem eval_validateSource_error {p : Nat} :
    eval src call ctx pos (.validateSource issue body) = .fail (.syntaxError p) ↔
      eval src call ctx pos body = .fail (.syntaxError p) ∨
      ∃ v q trace, eval src call ctx pos body = .hit v q trace ∧ issue src ctx v = some p := by
  rw [eval_validateSource, eval_validate_error]

end Spec.TypeScript.Initial
