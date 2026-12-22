import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {a : Form Out r α} {x : α} {y : β}

theorem eval_mapWithContext_hit {f : Context → α → β} :
    eval src call ctx pos (.mapWithContext f a) = .hit y stop tr ↔
      ∃ value, eval src call ctx pos a = .hit value stop tr ∧ y = f ctx value := by
  rw [eval_mapWithContext]
  cases eval src call ctx pos a <;> simp [eq_comm, and_left_comm, and_comm]

theorem eval_tag_hit {label : Alternative r} :
    eval src call ctx pos (.tag label a) = .hit x stop tr ↔
      enabled r label ctx = true ∧ ∃ inner, eval src call ctx pos a = .hit x stop inner ∧
        tr = { inner with marks := ⟨r, label.val, pos, stop⟩ :: inner.marks } := by
  rw [eval_tag]
  split
  next h =>
    cases eval src call ctx pos a <;> simp [markReply, h] <;> grind
  next h => simp [h]

end Spec.TypeScript.Initial

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {value : Node}

theorem assignmentFallback_hit (hit :
    eval src (run grammar src d) ctx pos assignmentFallback = .hit value stop tr) :
    (∃ headTrace, run grammar src d .conditional_expression ctx pos = .hit value stop headTrace ∧
      (value.kind.isLeftHandSide = false ∨ run grammar src d .assignment_operator ctx stop = .fail .miss)) ∨
    ∃ head op right q p first middle last,
      run grammar src d .conditional_expression ctx pos = .hit head q first ∧
      head.kind.isLeftHandSide = true ∧ run grammar src d .assignment_operator ctx q = .hit op p middle ∧
      run grammar src d .assignment_expression ctx p = .hit right stop last ∧
      value = Node.binaryWithToken ctx head op right := by
  obtain ⟨⟨head, tail⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  cases tail with
  | none =>
    obtain ⟨hh, ht⟩ := eval_suffix_none.mp h
    obtain ⟨_, first, hc, _⟩ := eval_tag_hit.mp hh
    refine .inl ⟨first, hc, ?_⟩
    rcases ht with disabled | miss
    · exact .inl disabled
    apply Or.inr
    rw [eval_tag, ite_eq_left (by rfl), eval_seq] at miss
    simp only [eval_cut, eval_ref] at miss
    cases he : run grammar src d .assignment_operator ctx stop with
    | fail reason => cases reason <;> simp [he, bindReply, markReply] at miss ⊢
    | hit op p =>
      cases hr : run grammar src d .assignment_expression ctx p with
      | fail reason => cases reason <;> simp [he, hr, bindReply, markReply, cutReply] at miss
      | hit => simp [he, hr, bindReply, markReply, cutReply] at miss
  | some pair =>
    obtain ⟨op, right⟩ := pair
    obtain ⟨q, _, _, hh, allow, ht, _⟩ := eval_suffix_some.mp h
    obtain ⟨_, first, hc, _⟩ := eval_tag_hit.mp hh
    obtain ⟨_, _, hs, _⟩ := eval_tag_hit.mp ht
    obtain ⟨p, middle, last, ho, hr, _⟩ := eval_seq_hit.mp hs
    exact .inr ⟨head, op, right, q, p, first, middle, last, hc, allow, ho, eval_cut_hit.mp hr, rfl⟩

theorem assignment_hit (hit :
    run grammar src (d + 1) .assignment_expression ctx pos = .hit value stop tr) :
    (∃ inner, run grammar src d .yield_expression ctx pos = .hit value stop inner ∧
      tr = { inner with marks := ⟨.assignment_expression, "yield", pos, stop⟩ :: inner.marks }) ∨
    (run grammar src d .yield_expression ctx pos = .fail .miss ∧
      ((∃ inner, run grammar src d .arrow_function ctx pos = .hit value stop inner ∧
        tr = { inner with marks := ⟨.assignment_expression, "arrow", pos, stop⟩ :: inner.marks }) ∨
      (run grammar src d .arrow_function ctx pos = .fail .miss ∧
        eval src (run grammar src d) ctx pos assignmentFallback = .hit value stop tr))) := by
  change eval src (run grammar src d) ctx pos assignmentExpression = _ at hit
  rw [assignmentExpression, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref] at hit
  cases hy : run grammar src d .yield_expression ctx pos with
  | fail reason =>
    cases reason <;> simp [hy, markReply, choiceReply] at hit
    refine .inr ⟨rfl, ?_⟩
    rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref] at hit
    cases ha : run grammar src d .arrow_function ctx pos with
    | fail why =>
      cases why <;> simp [ha, markReply, choiceReply] at hit
      exact .inr ⟨rfl, hit⟩
    | hit a p inner =>
      simp [ha, markReply, choiceReply] at hit
      obtain ⟨rfl, rfl, rfl⟩ := hit
      exact .inl ⟨inner, rfl, rfl⟩
  | hit y q inner =>
    simp [hy, markReply, choiceReply] at hit
    obtain ⟨rfl, rfl, rfl⟩ := hit
    exact .inl ⟨inner, rfl, rfl⟩

end Spec.TypeScript.Full
