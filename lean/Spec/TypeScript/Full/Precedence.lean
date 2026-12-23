import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.Precedence

open Initial.Graph

inductive Tier where
  | power | product | sum | shift | relational | equality | bitAnd | bitXor | bitOr
  | logicalAnd | logicalOr | conditional | assignment | comma
  deriving DecidableEq

def Tier.rule : Tier → Rule
  | .power => .exponentiation_expression
  | .product => .multiplicative
  | .sum => .additive
  | .shift => .shift
  | .relational => .relational
  | .equality => .equality
  | .bitAnd => .bitwise_and
  | .bitXor => .bitwise_xor
  | .bitOr => .bitwise_or
  | .logicalAnd => .logical_and
  | .logicalOr => .logical_or
  | .conditional => .conditional_expression
  | .assignment => .assignment_expression
  | .comma => .expression

def Tier.operand (t : Tier) : Rule :=
  if t = .power then .unary_expression else (Tier.ofNat (t.ctorIdx - 1)).rule

def tier : BinaryOp → Tier
  | .power => .power
  | .star | .slash | .percent => .product
  | .plus | .minus => .sum
  | .leftShift | .rightShift | .unsignedRightShift => .shift
  | .less | .greater | .lessEqual | .greaterEqual | .kwInstanceof | .kwIn => .relational
  | .equalEqual | .notEqual | .strictEqual | .strictNotEqual => .equality
  | .ampersand => .bitAnd
  | .caret => .bitXor
  | .bar => .bitOr
  | .logicalAnd => .logicalAnd
  | .logicalOr | .nullish => .logicalOr
  | .comma => .comma
  | _ => .assignment

def branch (r : Rule) (expected : List (List Step × Target)) : Bool :=
  match describe grammar r with
  | .error _ => false
  | .ok info => info.labels.any fun a =>
      let edges := info.edges.filter fun e => e.label == a
      decide (edges.map (fun e => (e.path, e.target)) = expected)

def Tier.entry : Tier → List Step
  | .comma => [.scope .expression]
  | _ => []

def Tier.head (t : Tier) : Bool :=
  if t = .power then branch t.rule
    [([.validate], .peek .normal), ([.validate], .ref t.operand), ([.validate], .peek .normal)]
  else branch t.rule [(t.entry, .ref t.operand)]

theorem ladder (t : Tier) :
    ranks.checked grammar t.rule = true ∧ ranks.rank t.rule = 7 + t.ctorIdx ∧
    ranks.rank t.rule = ranks.rank t.operand + 1 ∧ t.head = true := by
  refine ⟨grammar_checked _, ?_⟩
  cases t <;> decide +kernel

def suffix (op : BinaryOp) : Bool :=
  let t := tier op
  match t with
  | .power => branch t.rule [([], .tok .normal op.token), ([.cut], .ref t.rule)]
  | .assignment => branch .assignment_operator [([], .tok .normal op.token)] &&
      branch t.rule [([.suffix], .ref .assignment_operator), ([.suffix, .cut], .ref t.rule)]
  | _ =>
    let path := t.entry ++ [.many]
    let tokenPath := match op with
      | .kwIn => path ++ [.validate, .guard]
      | .kwInstanceof => path ++ [.validate]
      | _ => path
    branch t.rule [(tokenPath, .tok .normal op.token), (path ++ [.cut], .ref t.operand)]

theorem infixBranches (op : BinaryOp) :
    suffix op = true ∧ (tier op = .assignment ↔ op ∈ assignmentOps) := by
  cases op <;> decide +kernel

theorem conditional : branch .conditional_expression
    [([], .tok .normal .question), ([.cut, .scope .conditionalTrue], .ref .assignment_expression),
     ([.cut], .tok .normal .colon), ([.cut], .ref .assignment_expression)] = true := by
  decide +kernel

theorem assertion (a : Assertion) : branch .relational
    [([.many, .validate, .guard], .tok .normal a.token), ([.many, .cut], .ref .type)] = true := by
  cases a <;> decide +kernel

theorem afterAssertion (op : BinaryOp) (h : (tier op).ctorIdx < Tier.relational.ctorIdx) :
    branch .relational [([.many, .many], .tok .normal op.token),
      ([.many, .many, .cut], .ref (if op = .power then (tier op).rule else (tier op).operand)),
      ([.many, .many, .cut, .validate], .peek .normal)] = true := by
  cases op <;> first | exact absurd h (by decide) | decide +kernel

theorem leftFold (t : Tier) (hp : t ≠ .power) (hc : t ≠ .conditional) (ha : t ≠ .assignment) :
    ∃ (head : Body t.rule (Value t.rule)) (tail : Body t.rule (Value t.rule → Value t.rule)),
      grammar t.rule = some (
        let body := Initial.Form.foldLeft (fun left build => build left) head tail
        if t = .comma then .within .expression body else body) := by
  cases t <;> first | contradiction | exact ⟨_, _, rfl⟩

end Spec.TypeScript.Full.Precedence
