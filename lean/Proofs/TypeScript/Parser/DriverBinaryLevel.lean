import Proofs.TypeScript.Parser.DriverNodeRun
import Spec.TypeScript.Full.BinaryLevelsRun
import Spec.TypeScript.Full.RelationalRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

def Level.rule : Level → rule.NodeRule
  | .Multiplicative => .Multiplicative
  | .Additive => .Additive
  | .Shift => .Shift
  | .Relational => .Relational
  | .Equality => .Equality
  | .BitwiseAnd => .BitwiseAnd
  | .BitwiseXor => .BitwiseXor
  | .BitwiseOr => .BitwiseOr
  | .LogicalAnd => .LogicalAnd
  | .LogicalOr => .LogicalOr
  | .Expression => .Expression

def Level.operand : Level → rule.NodeRule
  | .Multiplicative => .ExponentiationExpression
  | .Additive => .Multiplicative
  | .Shift => .Additive
  | .Relational => .Shift
  | .Equality => .Relational
  | .BitwiseAnd => .Equality
  | .BitwiseXor => .BitwiseAnd
  | .BitwiseOr => .BitwiseXor
  | .LogicalAnd => .BitwiseOr
  | .LogicalOr => .LogicalAnd
  | .Expression => .AssignmentExpression

def Level.ops (l : Level) (ctx : Initial.Context) : List (Full.Infix (rule.decode (.Node l.rule))) :=
  match l with
  | .Multiplicative => Full.multiplicativeOps
  | .Additive => Full.additiveOps
  | .Shift => Full.shiftOps
  | .Relational => Full.relationalOps ctx.flags.allowIn
  | .Equality => Full.equalityOps
  | .BitwiseAnd => Full.bitwiseAndOps
  | .BitwiseXor => Full.bitwiseXorOps
  | .BitwiseOr => Full.bitwiseOrOps
  | .LogicalAnd => Full.logicalAndOps
  | .LogicalOr => Full.logicalOrOps
  | .Expression => Full.expressionOps

def Level.label (l : Level) : Spec.TypeScript.Alternative (rule.decode (.Node l.rule)) :=
  ⟨match l with
    | .Expression => "assignment"
    | _ => "operand", by cases l <;> decide⟩

def Level.scope (l : Level) (ctx : Initial.Context) : Initial.Context :=
  match l with
  | .Expression => ctx.enter .expression
  | _ => ctx

theorem operand_eq (l : Level) : operand l = ok l.operand := by
  cases l <;> rfl

theorem scope_eq (l : Level) (ctx : Initial.Context) :
    scope l (full.project ctx) = ok (full.project (l.scope ctx)) := by
  cases l <;> simp only [scope, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem scope_mode (l : Level) (ctx : Initial.Context) : (l.scope ctx).mode = ctx.mode := by
  cases l <;> rfl

private theorem accepts_single {r : Rule} {op : Full.Infix r} {k x : token.TokenKind}
    (tokenEq : specTokenKind x = op.op.token) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k x =
      ok ([op].find? (fun o => specTokenKind k == o.op.token)).isSome := by
  rw [kind_eq, tokenEq]
  by_cases h : specTokenKind k = op.op.token <;> simp [h]

private theorem accepts_cons {r : Rule} {op : Full.Infix r} {ops : List (Full.Infix r)}
    {k x : token.TokenKind} {rest : Result Bool} (tokenEq : specTokenKind x = op.op.token)
    (ih : rest = ok (ops.find? (fun o => specTokenKind k == o.op.token)).isSome) :
    (do let b ← token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k x
        if b then ok true else rest) =
      ok ((op :: ops).find? (fun o => specTokenKind k == o.op.token)).isSome := by
  rw [kind_eq, tokenEq, ih]
  by_cases h : specTokenKind k = op.op.token <;> simp [h]

theorem accepts_eq (l : Level) (k : token.TokenKind) (ctx : Initial.Context) :
    accepts l k ctx.flags.allowIn = ok ((l.ops ctx).find? (fun x => specTokenKind k == x.op.token)).isSome := by
  cases l <;>
    simp only [accepts, Level.ops, Full.multiplicativeOps, Full.additiveOps, Full.shiftOps,
      Full.equalityOps, Full.bitwiseAndOps, Full.bitwiseXorOps, Full.bitwiseOrOps, Full.logicalAndOps,
      Full.logicalOrOps, Full.expressionOps] <;>
    repeat' first | exact accepts_single rfl | refine accepts_cons rfl ?_
  cases ctx.flags.allowIn <;>
    simp only [Full.relationalOps, Full.relationalOthers, Full.relationalKeywords,
      Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append] <;>
    repeat' first | exact accepts_single rfl | refine accepts_cons rfl ?_ | rfl

variable {src : Source} {d pos : Nat} {ctx : Initial.Context}
  {s t : full.Parser} {v : Reply}

theorem post_operand (l : Level) :
    dispatch.StagePost (EntryRel src (rule.decode (.Node l.operand))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node l.operand)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d l.operand ctx pos) :=
  post_node l.operand (by cases l <;> rfl)

theorem post_level (l : Level) :
    dispatch.StagePost (EntryRel src (rule.decode (.Node l.rule))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node l.rule)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d l.rule ctx pos) :=
  post_node l.rule (by cases l <;> rfl)

theorem operand_progress (l : Level) : Full.ArrayProgress src (nodeRun src d l.operand ctx) := by
  exact nodeProgress l.operand (by cases l <;> rfl)

theorem run_level (l : Level) (d : Nat) (on : Full.driverRules (rule.decode (.Node l.rule)) = true) :
    nodeRun src (d + 1) l.rule ctx pos =
      Full.operatorReply src (l.scope ctx) pos d l.label (l.ops (l.scope ctx))
        (nodeRun src d l.operand (l.scope ctx)) := by
  by_cases rel : l = .Relational
  · subst l
    exact Full.run_incremental_relational (ctx := ctx) d on rfl
  have other : rule.decode (.Node l.rule) ≠ .relational := by
    cases l <;> first | contradiction | decide
  rw [Full.operatorReply_plain other]
  cases l with
  | Relational => contradiction
  | Multiplicative => exact Full.run_incremental_multiplicative (ctx := ctx) d on
  | Additive => exact Full.run_incremental_additive (ctx := ctx) d on
  | Shift => exact Full.run_incremental_shift (ctx := ctx) d on
  | Equality => exact Full.run_incremental_equality (ctx := ctx) d on
  | BitwiseAnd => exact Full.run_incremental_bitwise_and (ctx := ctx) d on
  | BitwiseXor => exact Full.run_incremental_bitwise_xor (ctx := ctx) d on
  | BitwiseOr => exact Full.run_incremental_bitwise_or (ctx := ctx) d on
  | LogicalAnd => exact Full.run_incremental_logical_and (ctx := ctx) d on
  | LogicalOr => exact Full.run_incremental_logical_or (ctx := ctx) d on
  | Expression => exact Full.run_incremental_expression (ctx := ctx) d on

end seedbed_typescript.parser.driver.binary
