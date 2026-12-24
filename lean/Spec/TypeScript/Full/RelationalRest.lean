import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.RelationalProgress

namespace Spec.TypeScript.Full

open Initial

def operatorEscaped (r : Rule) (op : BinaryOp) (t : Token) : Bool :=
  if r = .relational then op.escaped t else false

def operatorStep {r : Rule} (src : Read.Input) (ctx : Context) (call : Call Value)
    (ops : List (Infix r)) (child : Nat → Reply Node) (pos : Nat) : Reply (Node → Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match ops.find? (fun x => t.kind == x.op.token) with
    | none => operatorFallbackStep r src ctx call pos t
    | some op =>
      if operatorEscaped r op.op t then .fail (.syntaxError t.span.start)
      else binaryRight ctx pos op t (child t.span.stop)

def operatorRest {r : Rule} (src : Read.Input) (ctx : Context) (d : Nat) (ops : List (Infix r))
    (child : Nat → Reply Node) (left : Node) (pos fuel : Nat)
    (extra : Rule → Bool := driverRules) : Reply Node :=
  foldBuilders (operatorStep src ctx (Read.run (incremental extra) src d) ops child) left pos fuel
    (fun v q => .hit v q {})

def operatorReply {r : Rule} (src : Read.Input) (ctx : Context) (pos d : Nat)
    (label : Alternative r) (ops : List (Infix r)) (child : Nat → Reply Node)
    (extra : Rule → Bool := driverRules) : Reply Node :=
  bindReply (markReply r label.val pos (child pos)) (fun left q =>
    operatorRest src ctx d ops child left q (src.bytes.length - q + 1) extra)

variable {r : Rule} {src : Read.Input} {ctx : Context} {pos d fuel : Nat} {extra : Rule → Bool}
  {ops : List (Infix r)} {child : Nat → Reply Node} {left : Node} {label : Alternative r}

theorem operatorRest_plain (other : r ≠ .relational) :
    operatorRest src ctx d ops child left pos fuel extra =
      binaryRest src ctx ops child left pos fuel := by
  have step : operatorStep src ctx (Read.run (incremental extra) src d) ops child =
      binaryStep src ctx ops child := by
    funext p
    rw [operatorStep, binaryStep]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => rfl
    | ok t =>
      dsimp only
      cases ops.find? (fun x => t.kind == x.op.token) with
      | none => simp [operatorFallbackStep, operatorAssertion, other]
      | some => simp [operatorEscaped, other]
  rw [operatorRest, step, foldBuilders, binaryRest]

theorem operatorReply_plain (other : r ≠ .relational) :
    operatorReply src ctx pos d label ops child extra =
      binaryLevelReply src ctx pos label ops child := by
  simp only [operatorReply, operatorRest_plain other, binaryLevelReply]

theorem operatorRest_succ (progress : ArrayProgress src child) (fuel : Nat) :
    operatorRest src ctx d ops child left pos (fuel + 1) extra =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match ops.find? (fun x => t.kind == x.op.token) with
        | none =>
          operatorFallback r src ctx (Read.run (incremental extra) src d) left pos t
            (fun v q => operatorRest src ctx d ops child v q fuel extra)
        | some op =>
          if operatorEscaped r op.op t then .fail (.syntaxError t.span.start)
          else
            match cutReply t.span.stop (child t.span.stop) with
            | .fail why => .fail why
            | .hit v q first =>
              prependReply ⟨t :: first.tokens, ⟨r, op.label.val, pos, q⟩ :: first.marks⟩
                (operatorRest src ctx d ops child (Node.binary ctx left op.op t.span v) q fuel extra) := by
  rw [operatorRest, foldBuilders_succ, operatorStep]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases selected : ops.find? (fun x => t.kind == x.op.token) with
    | none => exact operatorFallback_step hs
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
          simp only [cutReply, foldBuilder, ite_eq_right (Nat.not_le_of_lt lt), operatorRest]

end Spec.TypeScript.Full
