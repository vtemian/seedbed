import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AssignmentOperator
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

def binaryRight {r : Rule} (ctx : Context) (pos : Nat) (op : Infix r) (t : Token)
    (answer : Reply Node) : Reply (Node → Node) :=
  match cutReply t.span.stop answer with
  | .fail why => .fail why
  | .hit value stop tr =>
    .hit (fun left => Node.binary ctx left op.op t.span value) stop
      ⟨t :: tr.tokens, ⟨r, op.label.val, pos, stop⟩ :: tr.marks⟩

def binaryStep {r : Rule} (src : Read.Input) (ctx : Context) (ops : List (Infix r))
    (child : Nat → Reply Node) (pos : Nat) : Reply (Node → Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match ops.find? (fun x => t.kind == x.op.token) with
    | none => .fail .miss
    | some op => binaryRight ctx pos op t (child t.span.stop)

def Infix.plain {r : Rule} (x : Infix r) (ctx : Context) : Bool :=
  enabled r x.label ctx && decide (x.op ≠ .kwIn ∧ x.op ≠ .kwInstanceof)

theorem BinaryOp.token_ne_eof (op : BinaryOp) : op.token ≠ .eof := by
  cases op <;> decide

variable {r : Rule} {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {child : Nat → Reply Node} {op : Infix r} {t : Token}

private theorem binaryRight_choice (a : Reply Node) (b : Reply (Node → Node)) :
    choiceReply (binaryRight ctx pos op t a) b = binaryRight ctx pos op t a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem binaryStep_append (xs ys : List (Infix r)) :
    choiceReply (binaryStep src ctx xs child pos) (binaryStep src ctx ys child pos) =
      binaryStep src ctx (xs ++ ys) child pos := by
  unfold binaryStep
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [List.find?_append]
    cases xs.find? (fun e => t.kind == e.op.token) with
    | none => rfl
    | some x => exact binaryRight_choice (op := x) (t := t) (ctx := ctx) (pos := pos) _ _

private theorem eval_binaryTail (operand : Body r Node) (x : Infix r)
    (active : x.plain ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (x.tail operand) =
      binaryStep src ctx [x] (fun p => Doc.eval src.entry src.bytes call ctx p operand) pos := by
  have ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp active
  have hk : x.op ≠ .kwIn ∧ x.op ≠ .kwInstanceof := of_decide_eq_true hn
  have plain : ¬ (x.op = .kwIn ∨ x.op = .kwInstanceof) := fun h => h.elim hk.1 hk.2
  simp only [Infix.tail, ite_eq_right plain, ite_eq_right hk.1]
  rw [Doc.eval_tag, ite_eq_left ha, Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, binaryStep]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = x.op.token
    · simp [h, x.op.token_ne_eof, Doc.eval_cut, binaryRight]
      cases cutReply t.span.stop (Doc.eval src.entry src.bytes call ctx t.span.stop operand) <;> rfl
    · have unselected : (t.kind == x.op.token) = false := by simpa using h
      simp [h, unselected, markReply]

private theorem eval_binaryEntries (operand : Body r Node) (xs ys : List (Infix r))
    (acc : Body r (Node → Node))
    (ha : Doc.eval src.entry src.bytes call ctx pos acc =
      binaryStep src ctx ys (fun p => Doc.eval src.entry src.bytes call ctx p operand) pos)
    (hs : ∀ x ∈ xs, x.plain ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (xs.foldl (fun a x => .choice a (x.tail operand)) acc) =
      binaryStep src ctx (ys ++ xs) (fun p => Doc.eval src.entry src.bytes call ctx p operand) pos := by
  induction xs generalizing ys acc with
  | nil => simpa only [List.foldl_nil, List.append_nil] using ha
  | cons x xs ih =>
    rw [List.foldl_cons, show ys ++ x :: xs = (ys ++ [x]) ++ xs by simp]
    apply ih
    · rw [Doc.eval_choice, ha, eval_binaryTail (src := src) operand x (hs x (by simp)), binaryStep_append]
    · exact fun y hy => hs y (List.mem_cons_of_mem _ hy)

theorem eval_binaryTails (operand : Body r Node) (first : Infix r) (rest : List (Infix r))
    (active : (first :: rest).all (fun op => op.plain ctx) = true) :
    Doc.eval src.entry src.bytes call ctx pos (binaryTails operand first rest) =
      binaryStep src ctx (first :: rest) (fun p => Doc.eval src.entry src.bytes call ctx p operand) pos := by
  have ok := List.all_eq_true.mp active
  exact eval_binaryEntries (src := src) operand rest [first] (first.tail operand)
    (eval_binaryTail (src := src) operand first (ok first (by simp)))
    (fun _ hx => ok _ (List.mem_cons_of_mem _ hx))

end Spec.TypeScript.Full
