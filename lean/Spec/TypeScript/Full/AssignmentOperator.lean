import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

theorem findToken_some {α : Type} {xs : List α} {key : α → TokenKind} {k : TokenKind}
    {x : α} (distinct : (xs.map key).Nodup) :
    xs.find? (fun y => k == key y) = some x ↔ x ∈ xs ∧ k = key x := by
  constructor
  · intro h
    have hit := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, eq_of_beq hit⟩
  rintro ⟨hx, rfl⟩
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hx with rfl | hm
    · exact List.find?_cons_of_pos (by simp)
    · have ne : key x ≠ key y := fun e => distinct.1 (List.mem_map.mpr ⟨x, hm, e⟩)
      have hn : (key x == key y) = false := by simpa using ne
      simpa only [List.find?_cons, hn] using ih distinct.2 hm

def assignmentSelect (k : TokenKind) : Option (Infix .assignment_operator) :=
  assignmentEntries.find? (fun x => k == x.op.token)

theorem assignmentSelect_some {k : TokenKind} {x : Infix .assignment_operator} :
    assignmentSelect k = some x ↔ x ∈ assignmentEntries ∧ k = x.op.token := by
  have hd := assignmentOps_distinct.2
  rw [assignmentOps, List.map_map] at hd
  exact findToken_some hd

theorem assignmentSelect_operator {k : TokenKind} {x : Infix .assignment_operator}
    (h : assignmentSelect k = some x) :
    BinaryOp.all.find? (fun op => k == op.token) = some x.op :=
  (findToken_some BinaryOp.distinct.1).mpr ⟨BinaryOp.complete _, (assignmentSelect_some.mp h).2⟩

def assignmentOperatorReply (src : Source) (ctx : Context) (pos : Nat)
    (select : TokenKind → Option (Infix .assignment_operator) := assignmentSelect) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match select t.kind with
    | none => .fail .miss
    | some x => .hit (x.op.node ctx t.span) t.span.stop
        ⟨[t], [⟨.assignment_operator, x.label.val, pos, t.span.stop⟩]⟩

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

private def entriesReply (src : Source) (ctx : Context) (pos : Nat)
    (xs : List (Infix .assignment_operator)) : Reply Node :=
  assignmentOperatorReply src ctx pos (fun k => xs.find? (fun e => k == e.op.token))

private theorem entries_append (xs ys : List (Infix .assignment_operator)) :
    choiceReply (entriesReply src ctx pos xs) (entriesReply src ctx pos ys) =
      entriesReply src ctx pos (xs ++ ys) := by
  unfold entriesReply assignmentOperatorReply
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [List.find?_append]
    cases xs.find? (fun e => t.kind == e.op.token) <;> rfl

private theorem eval_entry (x : Infix .assignment_operator) (hx : x ∈ assignmentEntries) :
    eval src call ctx pos (assignmentToken x) = entriesReply src ctx pos [x] := by
  have active : assignmentEntries.all (fun e =>
      enabled .assignment_operator e.label ctx && e.op.token != .eof) = true := by rfl
  have ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp active x hx)
  have ne : x.op.token ≠ .eof := by simpa using hn
  rw [assignmentToken, eval_tag, ite_eq_left ha, eval_mapWithContext, tok, eval,
    entriesReply, assignmentOperatorReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = x.op.token
    · simp [h, ne, markReply]
    · have hn : (t.kind == x.op.token) = false := by simpa using h
      simp [h, hn, markReply]

private theorem eval_entries (xs ys : List (Infix .assignment_operator))
    (acc : Body .assignment_operator Node)
    (ha : eval src call ctx pos acc = entriesReply src ctx pos ys)
    (hs : ∀ x ∈ xs, x ∈ assignmentEntries) :
    eval src call ctx pos (xs.foldl (fun a x => .choice a (assignmentToken x)) acc) =
      entriesReply src ctx pos (ys ++ xs) := by
  induction xs generalizing ys acc with
  | nil => simpa only [List.foldl_nil, List.append_nil] using ha
  | cons x xs ih =>
    rw [List.foldl_cons, show ys ++ x :: xs = (ys ++ [x]) ++ xs by simp]
    apply ih
    · rw [eval_choice, ha, eval_entry x (hs x (by simp)), entries_append]
    · exact fun y hy => hs y (List.mem_cons_of_mem _ hy)

theorem run_assignment_operator (d : Nat) :
    run grammar src (d + 1) .assignment_operator ctx pos = assignmentOperatorReply src ctx pos := by
  change eval src (run grammar src d) ctx pos assignmentOperator = _
  have hn : assignmentEntries ≠ [] := by simp [assignmentEntries]
  let first := assignmentEntries.head hn
  exact eval_entries (src := src) (call := run grammar src d) (ctx := ctx) (pos := pos)
    assignmentEntries.tail [first] (assignmentToken first)
    (eval_entry first (List.head_mem hn)) (fun _ hx => List.mem_of_mem_tail hx)

end Spec.TypeScript.Full
