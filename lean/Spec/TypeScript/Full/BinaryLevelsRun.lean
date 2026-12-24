import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BinaryRestRun

namespace Spec.TypeScript.Full

open Initial

variable {extra : Rule → Bool} {src : Read.Input} {ctx : Context} {pos : Nat}

def multiplicativeOps : List (Infix .multiplicative) :=
  [⟨⟨"multiply", by decide⟩, .star⟩,
   ⟨⟨"divide", by decide⟩, .slash⟩,
   ⟨⟨"remainder", by decide⟩, .percent⟩]

theorem run_incremental_multiplicative (d : Nat) (on : extra .multiplicative = true) :
    Read.run (incremental extra) src (d + 1) .multiplicative ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ multiplicativeOps
        (Read.run (incremental extra) src d .exponentiation_expression ctx) := by
  rw [Read.incremental_step (body := multiplicative) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos multiplicative = _
  rw [multiplicative, eval_binaryLevel (src := src)] <;> rfl

def additiveOps : List (Infix .additive) :=
  [⟨⟨"plus", by decide⟩, .plus⟩,
   ⟨⟨"minus", by decide⟩, .minus⟩]

theorem run_incremental_additive (d : Nat) (on : extra .additive = true) :
    Read.run (incremental extra) src (d + 1) .additive ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ additiveOps
        (Read.run (incremental extra) src d .multiplicative ctx) := by
  rw [Read.incremental_step (body := additive) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos additive = _
  rw [additive, eval_binaryLevel (src := src)] <;> rfl

def shiftOps : List (Infix .shift) :=
  [⟨⟨"left", by decide⟩, .leftShift⟩,
   ⟨⟨"right", by decide⟩, .rightShift⟩,
   ⟨⟨"unsigned_right", by decide⟩, .unsignedRightShift⟩]

theorem run_incremental_shift (d : Nat) (on : extra .shift = true) :
    Read.run (incremental extra) src (d + 1) .shift ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ shiftOps
        (Read.run (incremental extra) src d .additive ctx) := by
  rw [Read.incremental_step (body := shift) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos shift = _
  rw [shift, eval_binaryLevel (src := src)] <;> rfl

def equalityOps : List (Infix .equality) :=
  [⟨⟨"equal", by decide⟩, .equalEqual⟩,
   ⟨⟨"not_equal", by decide⟩, .notEqual⟩,
   ⟨⟨"strict_equal", by decide⟩, .strictEqual⟩,
   ⟨⟨"strict_not_equal", by decide⟩, .strictNotEqual⟩]

theorem run_incremental_equality (d : Nat) (on : extra .equality = true) :
    Read.run (incremental extra) src (d + 1) .equality ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ equalityOps
        (Read.run (incremental extra) src d .relational ctx) := by
  rw [Read.incremental_step (body := equality) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos equality = _
  rw [equality, eval_binaryLevel (src := src)] <;> rfl

def bitwiseAndOps : List (Infix .bitwise_and) :=
  [⟨⟨"and", by decide⟩, .ampersand⟩]

theorem run_incremental_bitwise_and (d : Nat) (on : extra .bitwise_and = true) :
    Read.run (incremental extra) src (d + 1) .bitwise_and ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseAndOps
        (Read.run (incremental extra) src d .equality ctx) := by
  rw [Read.incremental_step (body := bitwiseAnd) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos bitwiseAnd = _
  rw [bitwiseAnd, eval_binaryLevel (src := src)] <;> rfl

def bitwiseXorOps : List (Infix .bitwise_xor) :=
  [⟨⟨"xor", by decide⟩, .caret⟩]

theorem run_incremental_bitwise_xor (d : Nat) (on : extra .bitwise_xor = true) :
    Read.run (incremental extra) src (d + 1) .bitwise_xor ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseXorOps
        (Read.run (incremental extra) src d .bitwise_and ctx) := by
  rw [Read.incremental_step (body := bitwiseXor) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos bitwiseXor = _
  rw [bitwiseXor, eval_binaryLevel (src := src)] <;> rfl

def bitwiseOrOps : List (Infix .bitwise_or) :=
  [⟨⟨"or", by decide⟩, .bar⟩]

theorem run_incremental_bitwise_or (d : Nat) (on : extra .bitwise_or = true) :
    Read.run (incremental extra) src (d + 1) .bitwise_or ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ bitwiseOrOps
        (Read.run (incremental extra) src d .bitwise_xor ctx) := by
  rw [Read.incremental_step (body := bitwiseOr) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos bitwiseOr = _
  rw [bitwiseOr, eval_binaryLevel (src := src)] <;> rfl

def logicalAndOps : List (Infix .logical_and) :=
  [⟨⟨"and", by decide⟩, .logicalAnd⟩]

theorem run_incremental_logical_and (d : Nat) (on : extra .logical_and = true) :
    Read.run (incremental extra) src (d + 1) .logical_and ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ logicalAndOps
        (Read.run (incremental extra) src d .bitwise_or ctx) := by
  rw [Read.incremental_step (body := logicalAnd) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos logicalAnd = _
  rw [logicalAnd, eval_binaryLevel (src := src)] <;> rfl

def logicalOrOps : List (Infix .logical_or) :=
  [⟨⟨"or", by decide⟩, .logicalOr⟩,
   ⟨⟨"nullish", by decide⟩, .nullish⟩]

theorem run_incremental_logical_or (d : Nat) (on : extra .logical_or = true) :
    Read.run (incremental extra) src (d + 1) .logical_or ctx pos =
      binaryLevelReply src ctx pos ⟨"operand", by decide⟩ logicalOrOps
        (Read.run (incremental extra) src d .logical_and ctx) := by
  rw [Read.incremental_step (body := logicalOr) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos logicalOr = _
  rw [logicalOr, eval_binaryLevel (src := src)] <;> rfl

def expressionOps : List (Infix .expression) :=
  [⟨⟨"comma", by decide⟩, .comma⟩]

theorem run_incremental_expression (d : Nat) (on : extra .expression = true) :
    Read.run (incremental extra) src (d + 1) .expression ctx pos =
      binaryLevelReply src (ctx.enter .expression) pos ⟨"assignment", by decide⟩ expressionOps
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .expression)) := by
  rw [Read.incremental_step (body := expression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos expression = _
  rw [expression, Doc.eval_within, eval_binaryLevel (src := src)] <;> rfl

end Spec.TypeScript.Full
