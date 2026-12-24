import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.AfterTypeStep

namespace Spec.TypeScript.Full

open Initial

def foldBuilders (step : Nat → Reply (Node → Node)) (left : Node) (pos fuel : Nat)
    (finish : Node → Nat → Reply Node) : Reply Node :=
  bindReply (gather step pos fuel) (fun xs q => finish (xs.foldl (fun x f => f x) left) q)

def foldBuilder (answer : Reply (Node → Node)) (left : Node) (pos : Nat)
    (done : Reply Node) (more : Node → Nat → Reply Node) : Reply Node :=
  match answer with
  | .fail .miss => done
  | .fail why => .fail why
  | .hit f q tr =>
    if q ≤ pos then .fail .noProgress
    else prependReply tr (more (f left) q)

theorem foldBuilders_succ (step : Nat → Reply (Node → Node)) (left : Node) (pos fuel : Nat)
    (finish : Node → Nat → Reply Node) :
    foldBuilders step left pos (fuel + 1) finish =
      foldBuilder (step pos) left pos (finish left pos)
        (fun v q => foldBuilders step v q fuel finish) := by
  rw [foldBuilders, gather, foldBuilder.eq_def]
  cases step pos with
  | fail why =>
    cases why <;> try rfl
    exact bindReply_pure ([] : List (Node → Node)) pos
      (fun xs q => finish (xs.foldl (fun x f => f x) left) q)
  | hit f q first =>
    dsimp only
    by_cases h : q ≤ pos
    · simp only [ite_eq_left h, bindReply]
    simp only [ite_eq_right h, foldBuilders]
    cases gather step q fuel with
    | fail => rfl
    | hit xs stop tr =>
      dsimp only [bindReply, List.foldl]
      cases finish (xs.foldl (fun x g => g x) (f left)) stop <;>
        simp [prependReply, Derivation.append]

def afterTypeRest (src : Read.Input) (ctx : Context) (call : Call Value) (left : Node)
    (pos fuel : Nat) (finish : Node → Nat → Reply Node) : Reply Node :=
  foldBuilders (afterTypeStep src ctx call) left pos fuel finish

variable {src : Read.Input} {ctx : Context} {pos d stop fuel : Nat} {t : Token}
  {level : AfterLevel} {op : Infix .relational} {extra : Rule → Bool}
  {left value : Node} {tr : Derivation} {finish : Node → Nat → Reply Node}

theorem afterType_progress (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : afterTypeSelect t.kind = some (level, op))
    (hit : level.child (Read.run (incremental extra) src d) ctx t.span.stop = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have token := Read.scan_progress (src := src) hs (by rw [afterTypeSelect_token selected]; exact op.op.token_ne_eof)
  have progress : ArrayProgress src (level.child (Read.run (incremental extra) src d) ctx) := by
    intro p v q first valid child
    cases level with
    | powers => exact Read.incremental_progress (r := .exponentiation_expression) rfl valid child
    | sums => exact Read.incremental_progress (r := .multiplicative) rfl valid child
    | shifts => exact Read.incremental_progress (r := .additive) rfl valid child
  have right := progress token.2 hit
  exact ⟨Nat.lt_trans token.1 right.1, right.2⟩

theorem afterType_remaining (bound : src.bytes.length - pos < fuel + 1)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : afterTypeSelect t.kind = some (level, op))
    (hit : level.child (Read.run (incremental extra) src d) ctx t.span.stop = .hit value stop tr) :
    src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := afterType_progress hs selected hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

theorem afterTypeRest_succ (fuel : Nat) :
    afterTypeRest src ctx (Read.run (incremental extra) src d) left pos (fuel + 1) finish =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match afterTypeSelect t.kind with
        | none => finish left pos
        | some (level, op) =>
          match recoverExpression src ctx t.span.stop
              (level.child (Read.run (incremental extra) src d) ctx t.span.stop) with
          | .fail why => .fail why
          | .hit v q first =>
            prependReply ⟨t :: first.tokens, ⟨.relational, op.label.val, pos, q⟩ :: first.marks⟩
              (afterTypeRest src ctx (Read.run (incremental extra) src d)
                (Node.binary ctx left op.op t.span v) q fuel finish) := by
  rw [afterTypeRest, foldBuilders_succ, afterTypeStep]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases selected : afterTypeSelect t.kind with
    | none => rfl
    | some pair =>
      obtain ⟨level, op⟩ := pair
      dsimp only
      cases hit : level.child (Read.run (incremental extra) src d) ctx t.span.stop with
      | fail why =>
        cases why <;> try rfl
        simp only [recoverExpression_miss, missingExpressionReply]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal <;> rfl
      | hit v q first =>
        have lt := (afterType_progress hs selected hit).1
        simp only [recoverExpression, choiceReply, binaryRight, cutReply, foldBuilder,
          ite_eq_right (Nat.not_le_of_lt lt), afterTypeRest]

end Spec.TypeScript.Full
