import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {value : Node}

theorem assignmentFallback_hit (hit :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos assignmentFallback = .hit value stop tr) :
    (∃ headTrace, Read.run grammar src d .conditional_expression ctx pos = .hit value stop headTrace ∧
      (value.kind.isLeftHandSide = false ∨ Read.run grammar src d .assignment_operator ctx stop = .fail .miss)) ∨
    ∃ head op right q p first middle last,
      Read.run grammar src d .conditional_expression ctx pos = .hit head q first ∧
      head.kind.isLeftHandSide = true ∧ Read.run grammar src d .assignment_operator ctx q = .hit op p middle ∧
      Read.run grammar src d .assignment_expression ctx p = .hit right stop last ∧
      value = Node.binaryWithToken ctx head op right := by
  obtain ⟨⟨head, tail⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  cases tail with
  | none =>
    obtain ⟨hh, ht⟩ := Doc.eval_suffix_none.mp h
    obtain ⟨_, first, hc, _⟩ := Doc.eval_tag_hit.mp hh
    refine .inl ⟨first, hc, ?_⟩
    rcases ht with disabled | miss
    · exact .inl disabled
    apply Or.inr
    rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_seq] at miss
    simp only [Doc.eval_cut, Doc.eval_ref] at miss
    cases he : Read.run grammar src d .assignment_operator ctx stop with
    | fail reason => cases reason <;> simp [he, bindReply, markReply] at miss ⊢
    | hit op p =>
      cases hr : Read.run grammar src d .assignment_expression ctx p with
      | fail reason => cases reason <;> simp [he, hr, bindReply, markReply, cutReply] at miss
      | hit => simp [he, hr, bindReply, markReply, cutReply] at miss
  | some pair =>
    obtain ⟨op, right⟩ := pair
    obtain ⟨q, _, _, hh, allow, ht, _⟩ := Doc.eval_suffix_some.mp h
    obtain ⟨_, first, hc, _⟩ := Doc.eval_tag_hit.mp hh
    obtain ⟨_, _, hs, _⟩ := Doc.eval_tag_hit.mp ht
    obtain ⟨p, middle, last, ho, hr, _⟩ := Doc.eval_seq_hit.mp hs
    exact .inr ⟨head, op, right, q, p, first, middle, last, hc, allow, ho, Doc.eval_cut_hit.mp hr, rfl⟩

theorem assignment_hit (hit :
    Read.run grammar src (d + 1) .assignment_expression ctx pos = .hit value stop tr) :
    (∃ inner, Read.run grammar src d .yield_expression ctx pos = .hit value stop inner ∧
      tr = { inner with marks := ⟨.assignment_expression, "yield", pos, stop⟩ :: inner.marks }) ∨
    (Read.run grammar src d .yield_expression ctx pos = .fail .miss ∧
      ((∃ inner, Read.run grammar src d .arrow_function ctx pos = .hit value stop inner ∧
        tr = { inner with marks := ⟨.assignment_expression, "arrow", pos, stop⟩ :: inner.marks }) ∨
      (Read.run grammar src d .arrow_function ctx pos = .fail .miss ∧
        Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos assignmentFallback = .hit value stop tr))) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos assignmentExpression = _ at hit
  rw [assignmentExpression, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref] at hit
  cases hy : Read.run grammar src d .yield_expression ctx pos with
  | fail reason =>
    cases reason <;> simp [hy, markReply, choiceReply] at hit
    refine .inr ⟨rfl, ?_⟩
    rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref] at hit
    cases ha : Read.run grammar src d .arrow_function ctx pos with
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
