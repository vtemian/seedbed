import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BinaryRestRun
import Spec.TypeScript.Full.InitializerRun

namespace Spec.TypeScript.Full

open Initial

inductive AfterLevel where
  | powers | sums | shifts

def AfterLevel.first : AfterLevel → Infix .relational
  | .powers => ⟨⟨"after_power", by decide⟩, .power⟩
  | .sums => ⟨⟨"after_plus", by decide⟩, .plus⟩
  | .shifts => ⟨⟨"after_left_shift", by decide⟩, .leftShift⟩

def AfterLevel.rest : AfterLevel → List (Infix .relational)
  | .powers => [⟨⟨"after_multiply", by decide⟩, .star⟩,
      ⟨⟨"after_divide", by decide⟩, .slash⟩, ⟨⟨"after_remainder", by decide⟩, .percent⟩]
  | .sums => [⟨⟨"after_minus", by decide⟩, .minus⟩]
  | .shifts => [⟨⟨"after_right_shift", by decide⟩, .rightShift⟩,
      ⟨⟨"after_unsigned_right_shift", by decide⟩, .unsignedRightShift⟩]

def AfterLevel.operand : AfterLevel → Body .relational Node
  | .powers => .choice (.ref .exponentiation_expression) missingExpression
  | .sums => .choice (.ref .multiplicative) missingExpression
  | .shifts => .choice (.ref .additive) missingExpression

def AfterLevel.child (level : AfterLevel) (call : Call Value) (ctx : Context) : Nat → Reply Node :=
  match level with
  | .powers => call .exponentiation_expression ctx
  | .sums => call .multiplicative ctx
  | .shifts => call .additive ctx

def AfterLevel.find (level : AfterLevel) (kind : TokenKind) : Option (Infix .relational) :=
  (level.first :: level.rest).find? (fun x => kind == x.op.token)

def afterTypeSelect (kind : TokenKind) : Option (AfterLevel × Infix .relational) :=
  match AfterLevel.powers.find kind with
  | some op => some (.powers, op)
  | none =>
    match AfterLevel.sums.find kind with
    | some op => some (.sums, op)
    | none => (AfterLevel.shifts.find kind).map (fun op => (.shifts, op))

def afterTypeStep (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply (Node → Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match afterTypeSelect t.kind with
    | none => .fail .miss
    | some (level, op) => binaryRight ctx pos op t
        (recoverExpression src ctx t.span.stop (level.child call ctx t.span.stop))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {level : AfterLevel} {op : Infix .relational} {kind : TokenKind}

theorem afterTypeSelect_token (selected : afterTypeSelect kind = some (level, op)) :
    kind = op.op.token := by
  unfold afterTypeSelect at selected
  cases a : AfterLevel.powers.find kind with
  | some x =>
    rw [a] at selected
    cases selected
    unfold AfterLevel.find at a
    have picked := List.find?_some a
    exact eq_of_beq picked
  | none =>
    rw [a] at selected
    cases b : AfterLevel.sums.find kind with
    | some x =>
      rw [b] at selected
      cases selected
      unfold AfterLevel.find at b
      have picked := List.find?_some b
      exact eq_of_beq picked
    | none =>
      rw [b] at selected
      cases c : AfterLevel.shifts.find kind with
      | none => rw [c] at selected; contradiction
      | some x =>
        rw [c] at selected
        cases selected
        unfold AfterLevel.find at c
        have picked := List.find?_some c
        exact eq_of_beq picked

private theorem eval_afterOperand (level : AfterLevel) :
    Doc.eval src.entry src.bytes call ctx pos level.operand =
      recoverExpression src ctx pos (level.child call ctx pos) := by
  cases level <;> rw [AfterLevel.operand, Doc.eval_choice, Doc.eval_ref, missingExpression_result] <;> rfl

private theorem eval_afterLevel (level : AfterLevel) :
    Doc.eval src.entry src.bytes call ctx pos (binaryTails level.operand level.first level.rest) =
      binaryStep src ctx (level.first :: level.rest)
        (fun p => recoverExpression src ctx p (level.child call ctx p)) pos := by
  rw [eval_binaryTails (src := src) (ctx := ctx) level.operand level.first level.rest (by cases level <;> rfl)]
  simp only [eval_afterOperand (src := src)]

private theorem committed (t : Token) (a : Reply Node) (b : Reply (Node → Node)) :
    choiceReply (binaryRight ctx pos op t a) b = binaryRight ctx pos op t a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem afterType_eq : afterType =
    .choice (binaryTails AfterLevel.powers.operand AfterLevel.powers.first AfterLevel.powers.rest)
      (.choice (binaryTails AfterLevel.sums.operand AfterLevel.sums.first AfterLevel.sums.rest)
        (binaryTails AfterLevel.shifts.operand AfterLevel.shifts.first AfterLevel.shifts.rest)) := rfl

theorem eval_afterType :
    Doc.eval src.entry src.bytes call ctx pos afterType = afterTypeStep src ctx call pos := by
  rw [afterType_eq, Doc.eval_choice, Doc.eval_choice, eval_afterLevel (src := src), eval_afterLevel (src := src), eval_afterLevel (src := src)]
  simp only [binaryStep, afterTypeStep, afterTypeSelect, AfterLevel.find]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases (AfterLevel.powers.first :: AfterLevel.powers.rest).find?
      (fun x => t.kind == x.op.token) with
    | some op => exact committed (op := op) (ctx := ctx) (pos := pos) t _ _
    | none =>
      dsimp only
      cases (AfterLevel.sums.first :: AfterLevel.sums.rest).find?
        (fun x => t.kind == x.op.token) with
      | some op => exact committed (op := op) (ctx := ctx) (pos := pos) t _ _
      | none =>
        dsimp only
        cases (AfterLevel.shifts.first :: AfterLevel.shifts.rest).find?
          (fun x => t.kind == x.op.token) <;> rfl

end Spec.TypeScript.Full
