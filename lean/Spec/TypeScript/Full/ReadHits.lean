import Spec.TypeScript.Full.ReadSequence

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α β : Type} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {a : Form Out r α} {b : Form Out r β} {x : α} {y : β}

theorem eval_seq_hit :
    eval entry src call ctx pos (.seq a b) = .hit (x, y) stop tr ↔
      ∃ q first rest, eval entry src call ctx pos a = .hit x q first ∧
        eval entry src call ctx q b = .hit y stop rest ∧ tr = first.append rest := by
  rw [eval]
  cases eval entry src call ctx pos a with
  | fail => simp
  | hit v q first =>
    simp only [Reply.hit.injEq]
    cases h : eval entry src call ctx q b <;> simp [h, eq_comm, and_assoc, and_comm]

theorem eval_map_hit {f : α → β} :
    eval entry src call ctx pos (.map f a) = .hit y stop tr ↔
      ∃ value, eval entry src call ctx pos a = .hit value stop tr ∧ y = f value := by
  rw [eval]
  cases eval entry src call ctx pos a <;> simp [eq_comm, and_left_comm, and_comm]

theorem eval_validate_hit {issue : Context → α → Option Nat} :
    eval entry src call ctx pos (.validate issue a) = .hit x stop tr ↔
      eval entry src call ctx pos a = .hit x stop tr ∧ issue ctx x = none := by
  rw [eval]
  cases eval entry src call ctx pos a with
  | fail => simp
  | hit v q first => cases h : issue ctx v <;> simp [h] <;> grind

theorem eval_validate_error {issue : Context → α → Option Nat} {p : Nat} :
    eval entry src call ctx pos (.validate issue a) = .fail (.syntaxError p) ↔
      eval entry src call ctx pos a = .fail (.syntaxError p) ∨
      ∃ v q trace, eval entry src call ctx pos a = .hit v q trace ∧ issue ctx v = some p := by
  rw [eval]
  cases eval entry src call ctx pos a with
  | fail => simp
  | hit v q first => cases h : issue ctx v <;> simp [h]

theorem eval_validate_miss {issue : Context → α → Option Nat} :
    eval entry src call ctx pos (.validate issue a) = .fail .miss ↔
      eval entry src call ctx pos a = .fail .miss := by
  rw [eval]
  cases eval entry src call ctx pos a with
  | fail => rfl
  | hit v q first => cases h : issue ctx v <;> simp [h]

theorem eval_cut_hit :
    eval entry src call ctx pos (.cut a) = .hit x stop tr ↔ eval entry src call ctx pos a = .hit x stop tr := by
  rw [eval_cut]
  cases eval entry src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> simp [cutReply]

theorem eval_opt_some :
    eval entry src call ctx pos (opt a) = .hit (some x) stop tr ↔ eval entry src call ctx pos a = .hit x stop tr := by
  rw [eval_opt]
  cases eval entry src call ctx pos a with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply]

theorem eval_opt_none :
    eval entry src call ctx pos (opt a) = .hit none stop tr ↔
      eval entry src call ctx pos a = .fail .miss ∧ stop = pos ∧ tr = {} := by
  rw [eval_opt]
  cases eval entry src call ctx pos a with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply, eq_comm]

theorem eval_mapWithContext_hit {f : Context → α → β} :
    eval entry src call ctx pos (.mapWithContext f a) = .hit y stop tr ↔
      ∃ value, eval entry src call ctx pos a = .hit value stop tr ∧ y = f ctx value := by
  rw [eval_mapWithContext]
  cases eval entry src call ctx pos a <;> simp [eq_comm, and_left_comm, and_comm]

theorem eval_tag_hit {label : Spec.TypeScript.Alternative r} :
    eval entry src call ctx pos (.tag label a) = .hit x stop tr ↔
      enabled r label ctx = true ∧ ∃ inner, eval entry src call ctx pos a = .hit x stop inner ∧
        tr = { inner with marks := ⟨r, label.val, pos, stop⟩ :: inner.marks } := by
  rw [eval_tag]
  split
  next h =>
    cases eval entry src call ctx pos a <;> simp [markReply, h] <;> grind
  next h => simp [h]

theorem eval_scopedSeq_hit {scope : α → Scope} :
    eval entry src call ctx pos (.scopedSeq scope a b) = .hit (x, y) stop tr ↔
      ∃ q first rest, eval entry src call ctx pos a = .hit x q first ∧
        eval entry src call (ctx.enter (scope x)) q b = .hit y stop rest ∧ tr = first.append rest := by
  constructor
  · intro hit
    rw [eval] at hit
    split at hit
    · contradiction
    next v q first ha =>
      split at hit
      · contradiction
      next w p rest hb =>
        cases hit
        exact ⟨q, first, rest, ha, hb, rfl⟩
  · rintro ⟨q, first, rest, ha, hb, rfl⟩
    rw [eval, ha]
    simp only [hb]

end Spec.TypeScript.Initial.Doc
