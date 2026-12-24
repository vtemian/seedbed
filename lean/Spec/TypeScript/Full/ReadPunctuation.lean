import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.PunctuationEval
import Spec.TypeScript.Full.AssignmentOperator

namespace Spec.TypeScript.Full.Read

open Initial

section

variable {src : Input} {ctx : Context} {pos : Nat}

theorem run_empty_statement (d : Nat) :
    Read.run grammar src (d + 1) .empty_statement ctx pos =
      emptyStatementLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := emptyStatementLeaf) ⟨rfl, by decide⟩

theorem run_semicolon_element (d : Nat) :
    Read.run grammar src (d + 1) .semicolon_element ctx pos =
      semicolonElementLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := semicolonElementLeaf) ⟨rfl, by decide⟩

theorem run_rest_binding (d : Nat) :
    Read.run grammar src (d + 1) .rest_binding ctx pos =
      restBindingLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := restBindingLeaf) ⟨rfl, by decide⟩

theorem run_rest_parameter (d : Nat) :
    Read.run grammar src (d + 1) .rest_parameter ctx pos =
      restParameterLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := restParameterLeaf) ⟨rfl, by decide⟩

theorem run_jsdoc_all_type (d : Nat) :
    Read.run grammar src (d + 1) .jsdoc_all_type ctx pos =
      jsdocAllTypeLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter) :=
  eval_leaf (src := src) .typeDelimiter (leaf := jsdocAllTypeLeaf) ⟨rfl, by decide⟩

theorem run_definite_assignment (d : Nat) :
    Read.run grammar src (d + 1) .definite_assignment ctx pos =
      definiteAssignmentLeaf.readSameLine ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos definiteAssignment = _
  rw [definiteAssignment, Doc.eval, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang <;> cases hl : t.precedingLineBreak <;>
      simp [Leaf.readSameLine, Leaf.read, Leaf.hit, definiteAssignmentLeaf, hk, hl]

end

def assignmentOperatorReply (src : Input) (ctx : Context) (pos : Nat)
    (select : TokenKind → Option (Infix .assignment_operator) := assignmentSelect) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match select t.kind with
    | none => .fail .miss
    | some x => .hit (x.op.node ctx t.span) t.span.stop
        ⟨[t], [⟨.assignment_operator, x.label.val, pos, t.span.stop⟩]⟩

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

private def entriesReply (src : Input) (ctx : Context) (pos : Nat)
    (xs : List (Infix .assignment_operator)) : Reply Node :=
  assignmentOperatorReply src ctx pos (fun k => xs.find? (fun e => k == e.op.token))

private theorem entries_append (xs ys : List (Infix .assignment_operator)) :
    choiceReply (entriesReply src ctx pos xs) (entriesReply src ctx pos ys) =
      entriesReply src ctx pos (xs ++ ys) := by
  unfold entriesReply assignmentOperatorReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [List.find?_append]
    cases xs.find? (fun e => t.kind == e.op.token) <;> rfl

private theorem eval_entry (x : Infix .assignment_operator) (hx : x ∈ assignmentEntries) :
    Doc.eval src.entry src.bytes call ctx pos (assignmentToken x) = entriesReply src ctx pos [x] := by
  have active : assignmentEntries.all (fun e =>
      enabled .assignment_operator e.label ctx && e.op.token != .eof) = true := by rfl
  have ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp active x hx)
  have ne : x.op.token ≠ .eof := by simpa using hn
  rw [assignmentToken, Doc.eval_tag, ite_eq_left ha, Doc.eval_mapWithContext, tok, Doc.eval,
    entriesReply, assignmentOperatorReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = x.op.token
    · simp [h, ne, markReply]
    · have hn : (t.kind == x.op.token) = false := by simpa using h
      simp [h, hn, markReply]

private theorem eval_entries (xs ys : List (Infix .assignment_operator))
    (acc : Body .assignment_operator Node)
    (ha : Doc.eval src.entry src.bytes call ctx pos acc = entriesReply src ctx pos ys)
    (hs : ∀ x ∈ xs, x ∈ assignmentEntries) :
    Doc.eval src.entry src.bytes call ctx pos (xs.foldl (fun a x => .choice a (assignmentToken x)) acc) =
      entriesReply src ctx pos (ys ++ xs) := by
  induction xs generalizing ys acc with
  | nil => simpa only [List.foldl_nil, List.append_nil] using ha
  | cons x xs ih =>
    rw [List.foldl_cons, show ys ++ x :: xs = (ys ++ [x]) ++ xs by simp]
    apply ih
    · rw [Doc.eval_choice, ha, eval_entry (src := src) x (hs x (by simp)), entries_append]
    · exact fun y hy => hs y (List.mem_cons_of_mem _ hy)

theorem run_assignment_operator (d : Nat) :
    Read.run grammar src (d + 1) .assignment_operator ctx pos = assignmentOperatorReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos assignmentOperator = _
  have hn : assignmentEntries ≠ [] := by simp [assignmentEntries]
  let first := assignmentEntries.head hn
  exact eval_entries (src := src) (call := Read.run grammar src d) (ctx := ctx) (pos := pos)
    assignmentEntries.tail [first] (assignmentToken first)
    (eval_entry (src := src) first (List.head_mem hn)) (fun _ hx => List.mem_of_mem_tail hx)

end Spec.TypeScript.Full.Read
