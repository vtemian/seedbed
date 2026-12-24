import Spec.TypeScript.Combinators

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {a : Form Out r α} {b : Form Out r β} {x : α} {y : β}

theorem eval_seq_hit :
    eval src call ctx pos (.seq a b) = .hit (x, y) stop tr ↔
      ∃ q first rest, eval src call ctx pos a = .hit x q first ∧
        eval src call ctx q b = .hit y stop rest ∧ tr = first.append rest := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => simp
  | hit v q first =>
    simp only [Reply.hit.injEq]
    cases h : eval src call ctx q b <;> simp [h, eq_comm, and_assoc, and_comm]

theorem eval_map_hit {f : α → β} :
    eval src call ctx pos (.map f a) = .hit y stop tr ↔
      ∃ value, eval src call ctx pos a = .hit value stop tr ∧ y = f value := by
  rw [eval]
  cases eval src call ctx pos a <;> simp [eq_comm, and_left_comm, and_comm]

theorem eval_validate_hit {issue : Context → α → Option Nat} :
    eval src call ctx pos (.validate issue a) = .hit x stop tr ↔
      eval src call ctx pos a = .hit x stop tr ∧ issue ctx x = none := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => simp
  | hit v q first => cases h : issue ctx v <;> simp [h] <;> grind

theorem eval_validate_error {issue : Context → α → Option Nat} {p : Nat} :
    eval src call ctx pos (.validate issue a) = .fail (.syntaxError p) ↔
      eval src call ctx pos a = .fail (.syntaxError p) ∨
      ∃ v q trace, eval src call ctx pos a = .hit v q trace ∧ issue ctx v = some p := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => simp
  | hit v q first => cases h : issue ctx v <;> simp [h]

theorem eval_validate_miss {issue : Context → α → Option Nat} :
    eval src call ctx pos (.validate issue a) = .fail .miss ↔
      eval src call ctx pos a = .fail .miss := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit v q first => cases h : issue ctx v <;> simp [h]

theorem eval_cut_hit :
    eval src call ctx pos (.cut a) = .hit x stop tr ↔ eval src call ctx pos a = .hit x stop tr := by
  rw [eval_cut]
  cases eval src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> simp [cutReply]

theorem eval_opt_some :
    eval src call ctx pos (opt a) = .hit (some x) stop tr ↔ eval src call ctx pos a = .hit x stop tr := by
  rw [eval_opt]
  cases eval src call ctx pos a with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply]

theorem eval_opt_none :
    eval src call ctx pos (opt a) = .hit none stop tr ↔
      eval src call ctx pos a = .fail .miss ∧ stop = pos ∧ tr = {} := by
  rw [eval_opt]
  cases eval src call ctx pos a with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply, eq_comm]

end Spec.TypeScript.Initial
