import Spec.TypeScript.Fold
import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (tok)

structure Infix (r : Rule) where
  label : Alternative r
  op : BinaryOp

def BinaryOp.escaped (op : BinaryOp) (t : Token) : Bool :=
  (op == .kwIn || op == .kwInstanceof) && (t.flags.fixed || t.flags.braced)

def Infix.tail {r} (entry : Infix r) (operand : Body r Node) : Body r (Node → Node) :=
  let operator := tok (r := r) (Out := Value) entry.op.token
  let allowed := if entry.op = .kwIn then
      .guard (fun ctx _ => ctx.flags.allowIn) operator
    else operator
  let checked := if entry.op = .kwIn ∨ entry.op = .kwInstanceof then
      .validate (fun _ t => if entry.op.escaped t then some t.span.start else none) allowed
    else allowed
  .tag entry.label (.mapWithContext (fun ctx (t, right) left =>
    Node.binary ctx left entry.op t.span right) (.seq checked (.cut operand)))

def binaryTails {r} (operand : Body r Node)
    (first : Infix r) (rest : List (Infix r) := []) : Body r (Node → Node) :=
  rest.foldl (fun acc op => .choice acc (op.tail operand)) (first.tail operand)

def binaryLevel {r} (label : Alternative r) (operand : Body r Node)
    (first : Infix r) (rest : List (Infix r) := []) : Body r Node :=
  .foldLeft (fun left build => build left) (.tag label operand) (binaryTails operand first rest)

def multiplicative : Body .multiplicative Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .exponentiation_expression)
    ⟨⟨"multiply", by decide⟩, .star⟩
    [⟨⟨"divide", by decide⟩, .slash⟩, ⟨⟨"remainder", by decide⟩, .percent⟩]

def additive : Body .additive Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .multiplicative)
    ⟨⟨"plus", by decide⟩, .plus⟩ [⟨⟨"minus", by decide⟩, .minus⟩]

def shift : Body .shift Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .additive)
    ⟨⟨"left", by decide⟩, .leftShift⟩
    [⟨⟨"right", by decide⟩, .rightShift⟩, ⟨⟨"unsigned_right", by decide⟩, .unsignedRightShift⟩]

inductive Assertion where
  | asType | satisfies

def Assertion.token : Assertion → TokenKind
  | .asType => .kwAs
  | .satisfies => .kwSatisfies

def Assertion.label : Assertion → Alternative .relational
  | .asType => ⟨"as", by decide⟩
  | .satisfies => ⟨"satisfies", by decide⟩

def Assertion.build (a : Assertion) (ctx : Initial.Context) (left ty : Node) : Node :=
  let span : Span := ⟨left.span.start, ty.span.stop⟩
  match a with
  | .asType => Node.inContext ctx span .asExpression (.child left (.child ty .nil))
  | .satisfies => Node.inContext ctx span .satisfiesExpression (.child left (.child ty .nil))

def Assertion.tail (a : Assertion) : Body .relational (Node → Node) :=
  .tag a.label (.mapWithContext (fun ctx (_, ty) left => a.build ctx left ty)
    (.seq (.validate (fun _ t => if t.flags.fixed || t.flags.braced then some t.span.start else none)
      (postfixToken a.token)) (.cut (.ref .type))))

def afterType : Body .relational (Node → Node) :=
  let powers := binaryTails (r := .relational) (.choice (.ref .exponentiation_expression) missingExpression)
    ⟨⟨"after_power", by decide⟩, .power⟩
    [⟨⟨"after_multiply", by decide⟩, .star⟩, ⟨⟨"after_divide", by decide⟩, .slash⟩,
     ⟨⟨"after_remainder", by decide⟩, .percent⟩]
  let sums := binaryTails (r := .relational) (.choice (.ref .multiplicative) missingExpression)
    ⟨⟨"after_plus", by decide⟩, .plus⟩ [⟨⟨"after_minus", by decide⟩, .minus⟩]
  let shifts := binaryTails (r := .relational) (.choice (.ref .additive) missingExpression)
    ⟨⟨"after_left_shift", by decide⟩, .leftShift⟩
    [⟨⟨"after_right_shift", by decide⟩, .rightShift⟩,
     ⟨⟨"after_unsigned_right_shift", by decide⟩, .unsignedRightShift⟩]
  .choice powers (.choice sums shifts)

def assertionSuffix : Body .relational (Node → Node) :=
  .map (fun (mk, ops) left => ops.foldl (fun x f => f x) (mk left))
    (.seq (.choice Assertion.asType.tail Assertion.satisfies.tail) (.many afterType))

def relational : Body .relational Node :=
  let comparisons := binaryTails (r := .relational) (.ref .shift)
    ⟨⟨"less", by decide⟩, .less⟩
    [⟨⟨"greater", by decide⟩, .greater⟩, ⟨⟨"less_equal", by decide⟩, .lessEqual⟩,
     ⟨⟨"greater_equal", by decide⟩, .greaterEqual⟩, ⟨⟨"instanceof", by decide⟩, .kwInstanceof⟩,
     ⟨⟨"in", by decide⟩, .kwIn⟩]
  .foldLeft (fun left build => build left) (.tag ⟨"operand", by decide⟩ (.ref .shift))
    (.choice comparisons assertionSuffix)

def equality : Body .equality Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .relational)
    ⟨⟨"equal", by decide⟩, .equalEqual⟩
    [⟨⟨"not_equal", by decide⟩, .notEqual⟩, ⟨⟨"strict_equal", by decide⟩, .strictEqual⟩,
     ⟨⟨"strict_not_equal", by decide⟩, .strictNotEqual⟩]

def bitwiseAnd : Body .bitwise_and Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .equality) ⟨⟨"and", by decide⟩, .ampersand⟩

def bitwiseXor : Body .bitwise_xor Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .bitwise_and) ⟨⟨"xor", by decide⟩, .caret⟩

def bitwiseOr : Body .bitwise_or Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .bitwise_xor) ⟨⟨"or", by decide⟩, .bar⟩

def logicalAnd : Body .logical_and Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .bitwise_or) ⟨⟨"and", by decide⟩, .logicalAnd⟩

def logicalOr : Body .logical_or Node :=
  binaryLevel ⟨"operand", by decide⟩ (.ref .logical_and)
    ⟨⟨"or", by decide⟩, .logicalOr⟩ [⟨⟨"nullish", by decide⟩, .nullish⟩]

end Spec.TypeScript.Full
