import Spec.TypeScript.Full.BinaryRestRun

namespace Spec.TypeScript.Full

open Initial

variable {extra : Rule → Bool} {src : Source} {ctx : Context} {pos : Nat}

def multiplicativeOps : List (Infix .multiplicative) :=
  [⟨⟨"multiply", by decide⟩, .star⟩,
   ⟨⟨"divide", by decide⟩, .slash⟩,
   ⟨⟨"remainder", by decide⟩, .percent⟩]

theorem run_incremental_multiplicative (d : Nat) (on : extra .multiplicative = true) :
    run (incremental extra) src (d + 1) .multiplicative ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ multiplicativeOps
        (run (incremental extra) src d .exponentiation_expression ctx) := by
  rw [run, incremental_step (body := multiplicative) on rfl]
  change eval src (run (incremental extra) src d) ctx pos multiplicative = _
  rw [multiplicative, eval_binaryLevel] <;> rfl

def additiveOps : List (Infix .additive) :=
  [⟨⟨"plus", by decide⟩, .plus⟩,
   ⟨⟨"minus", by decide⟩, .minus⟩]

theorem run_incremental_additive (d : Nat) (on : extra .additive = true) :
    run (incremental extra) src (d + 1) .additive ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ additiveOps
        (run (incremental extra) src d .multiplicative ctx) := by
  rw [run, incremental_step (body := additive) on rfl]
  change eval src (run (incremental extra) src d) ctx pos additive = _
  rw [additive, eval_binaryLevel] <;> rfl

def shiftOps : List (Infix .shift) :=
  [⟨⟨"left", by decide⟩, .leftShift⟩,
   ⟨⟨"right", by decide⟩, .rightShift⟩,
   ⟨⟨"unsigned_right", by decide⟩, .unsignedRightShift⟩]

theorem run_incremental_shift (d : Nat) (on : extra .shift = true) :
    run (incremental extra) src (d + 1) .shift ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ shiftOps
        (run (incremental extra) src d .additive ctx) := by
  rw [run, incremental_step (body := shift) on rfl]
  change eval src (run (incremental extra) src d) ctx pos shift = _
  rw [shift, eval_binaryLevel] <;> rfl

def equalityOps : List (Infix .equality) :=
  [⟨⟨"equal", by decide⟩, .equalEqual⟩,
   ⟨⟨"not_equal", by decide⟩, .notEqual⟩,
   ⟨⟨"strict_equal", by decide⟩, .strictEqual⟩,
   ⟨⟨"strict_not_equal", by decide⟩, .strictNotEqual⟩]

theorem run_incremental_equality (d : Nat) (on : extra .equality = true) :
    run (incremental extra) src (d + 1) .equality ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ equalityOps
        (run (incremental extra) src d .relational ctx) := by
  rw [run, incremental_step (body := equality) on rfl]
  change eval src (run (incremental extra) src d) ctx pos equality = _
  rw [equality, eval_binaryLevel] <;> rfl

def bitwiseAndOps : List (Infix .bitwise_and) :=
  [⟨⟨"and", by decide⟩, .ampersand⟩]

theorem run_incremental_bitwise_and (d : Nat) (on : extra .bitwise_and = true) :
    run (incremental extra) src (d + 1) .bitwise_and ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseAndOps
        (run (incremental extra) src d .equality ctx) := by
  rw [run, incremental_step (body := bitwiseAnd) on rfl]
  change eval src (run (incremental extra) src d) ctx pos bitwiseAnd = _
  rw [bitwiseAnd, eval_binaryLevel] <;> rfl

def bitwiseXorOps : List (Infix .bitwise_xor) :=
  [⟨⟨"xor", by decide⟩, .caret⟩]

theorem run_incremental_bitwise_xor (d : Nat) (on : extra .bitwise_xor = true) :
    run (incremental extra) src (d + 1) .bitwise_xor ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseXorOps
        (run (incremental extra) src d .bitwise_and ctx) := by
  rw [run, incremental_step (body := bitwiseXor) on rfl]
  change eval src (run (incremental extra) src d) ctx pos bitwiseXor = _
  rw [bitwiseXor, eval_binaryLevel] <;> rfl

def bitwiseOrOps : List (Infix .bitwise_or) :=
  [⟨⟨"or", by decide⟩, .bar⟩]

theorem run_incremental_bitwise_or (d : Nat) (on : extra .bitwise_or = true) :
    run (incremental extra) src (d + 1) .bitwise_or ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseOrOps
        (run (incremental extra) src d .bitwise_xor ctx) := by
  rw [run, incremental_step (body := bitwiseOr) on rfl]
  change eval src (run (incremental extra) src d) ctx pos bitwiseOr = _
  rw [bitwiseOr, eval_binaryLevel] <;> rfl

def logicalAndOps : List (Infix .logical_and) :=
  [⟨⟨"and", by decide⟩, .logicalAnd⟩]

theorem run_incremental_logical_and (d : Nat) (on : extra .logical_and = true) :
    run (incremental extra) src (d + 1) .logical_and ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ logicalAndOps
        (run (incremental extra) src d .bitwise_or ctx) := by
  rw [run, incremental_step (body := logicalAnd) on rfl]
  change eval src (run (incremental extra) src d) ctx pos logicalAnd = _
  rw [logicalAnd, eval_binaryLevel] <;> rfl

def logicalOrOps : List (Infix .logical_or) :=
  [⟨⟨"or", by decide⟩, .logicalOr⟩,
   ⟨⟨"nullish", by decide⟩, .nullish⟩]

theorem run_incremental_logical_or (d : Nat) (on : extra .logical_or = true) :
    run (incremental extra) src (d + 1) .logical_or ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ logicalOrOps
        (run (incremental extra) src d .logical_and ctx) := by
  rw [run, incremental_step (body := logicalOr) on rfl]
  change eval src (run (incremental extra) src d) ctx pos logicalOr = _
  rw [logicalOr, eval_binaryLevel] <;> rfl

def expressionOps : List (Infix .expression) :=
  [⟨⟨"comma", by decide⟩, .comma⟩]

theorem run_incremental_expression (d : Nat) (on : extra .expression = true) :
    run (incremental extra) src (d + 1) .expression ctx pos =
      binaryLevelReply src (ctx.enter .expression) pos ⟨"assignment", by decide⟩ expressionOps
        (run (incremental extra) src d .assignment_expression (ctx.enter .expression)) := by
  rw [run, incremental_step (body := expression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos expression = _
  rw [expression, eval_within, eval_binaryLevel] <;> rfl

end Spec.TypeScript.Full
