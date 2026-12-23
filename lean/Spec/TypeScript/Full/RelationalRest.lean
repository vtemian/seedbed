import Spec.TypeScript.Full.BinaryRestRun

namespace Spec.TypeScript.Full

open Initial

def relationalIssue (d : Nat) (t : Token) : Option Failure :=
  if t.kind = .kwAs ∨ t.kind = .kwSatisfies then
    if t.precedingLineBreak then none
    else if t.flags.fixed || t.flags.braced then some (.syntaxError t.span.start)
    else some (if d = 0 then .exhausted else .pending .type)
  else none

def operatorIssue (r : Rule) (d : Nat) (t : Token) : Option Failure :=
  if r = .relational then relationalIssue d t else none

def operatorEscaped (r : Rule) (op : BinaryOp) (t : Token) : Bool :=
  if r = .relational then op.escaped t else false

def operatorStep {r : Rule} (src : Source) (ctx : Context) (d : Nat) (ops : List (Infix r))
    (child : Nat → Reply Node) (pos : Nat) : Reply (Node → Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match ops.find? (fun x => t.kind == x.op.token) with
    | none => .fail ((operatorIssue r d t).getD .miss)
    | some op =>
      if operatorEscaped r op.op t then .fail (.syntaxError t.span.start)
      else binaryRight ctx pos op t (child t.span.stop)

def operatorRest {r : Rule} (src : Source) (ctx : Context) (d : Nat) (ops : List (Infix r))
    (child : Nat → Reply Node) (left : Node) (pos fuel : Nat) : Reply Node :=
  bindReply (gather (operatorStep src ctx d ops child) pos fuel) (fun xs stop =>
    .hit (xs.foldl (fun value build => build value) left) stop {})

def operatorReply {r : Rule} (src : Source) (ctx : Context) (pos d : Nat)
    (label : Alternative r) (ops : List (Infix r)) (child : Nat → Reply Node) : Reply Node :=
  bindReply (markReply r label.val pos (child pos)) (fun left q =>
    operatorRest src ctx d ops child left q (src.length - q + 1))

variable {r : Rule} {src : Source} {ctx : Context} {pos d fuel : Nat}
  {ops : List (Infix r)} {child : Nat → Reply Node} {left : Node} {label : Alternative r}

theorem operatorRest_plain (other : r ≠ .relational) :
    operatorRest src ctx d ops child left pos fuel = binaryRest src ctx ops child left pos fuel := by
  have step : operatorStep src ctx d ops child = binaryStep src ctx ops child := by
    funext p
    rw [operatorStep, binaryStep]
    cases scan src p .normal ctx.mode with
    | error => rfl
    | ok t =>
      dsimp only
      cases ops.find? (fun x => t.kind == x.op.token) with
      | none => simp [operatorIssue, other]
      | some => simp [operatorEscaped, other]
  rw [operatorRest, step, binaryRest]

theorem operatorReply_plain (other : r ≠ .relational) :
    operatorReply src ctx pos d label ops child = binaryLevelReply src ctx pos label ops child := by
  simp only [operatorReply, operatorRest_plain other, binaryLevelReply]

theorem operatorIssue_ne_miss (r : Rule) (d : Nat) (t : Token) :
    operatorIssue r d t ≠ some .miss := by
  by_cases rel : r = .relational
  case neg => simp [operatorIssue, rel]
  by_cases kw : t.kind = .kwAs ∨ t.kind = .kwSatisfies
  case neg => simp [operatorIssue, rel, relationalIssue, kw]
  rw [operatorIssue, ite_eq_left rel, relationalIssue, ite_eq_left kw]
  cases t.precedingLineBreak <;> cases (t.flags.fixed || t.flags.braced) <;> cases d <;> simp

theorem operatorRest_succ (progress : ArrayProgress src child) (fuel : Nat) :
    operatorRest src ctx d ops child left pos (fuel + 1) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match ops.find? (fun x => t.kind == x.op.token) with
        | none =>
          match operatorIssue r d t with
          | none => .hit left pos {}
          | some why => .fail why
        | some op =>
          if operatorEscaped r op.op t then .fail (.syntaxError t.span.start)
          else
            match cutReply t.span.stop (child t.span.stop) with
            | .fail why => .fail why
            | .hit v q first =>
              prependReply ⟨t :: first.tokens, ⟨r, op.label.val, pos, q⟩ :: first.marks⟩
                (operatorRest src ctx d ops child (Node.binary ctx left op.op t.span v) q fuel) := by
  rw [operatorRest, gather, operatorStep]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    cases selected : ops.find? (fun x => t.kind == x.op.token) with
    | none =>
      dsimp only
      cases issue : operatorIssue r d t with
      | none => rfl
      | some why =>
        cases why <;> first | rfl | exact False.elim (operatorIssue_ne_miss r d t issue)
    | some op =>
      dsimp only
      cases operatorEscaped r op.op t with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, binaryRight]
        cases hit : child t.span.stop with
        | fail why => cases why <;> rfl
        | hit v q first =>
          have lt := (binaryOperator_progress progress hs selected hit).1
          simp only [cutReply, ite_eq_right (Nat.not_le_of_lt lt), operatorRest]
          cases gather (operatorStep src ctx d ops child) q fuel <;>
            simp [bindReply, prependReply, Derivation.append]

end Spec.TypeScript.Full
