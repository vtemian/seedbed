import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial (Context)

inductive BinaryOp where
  | power | star | slash | percent | plus | minus | leftShift | rightShift | unsignedRightShift
  | less | greater | lessEqual | greaterEqual | kwInstanceof | kwIn
  | equalEqual | notEqual | strictEqual | strictNotEqual
  | ampersand | caret | bar | logicalAnd | logicalOr | nullish | comma
  | equal | plusAssign | minusAssign | starAssign | powerAssign | slashAssign | percentAssign
  | leftShiftAssign | rightShiftAssign | unsignedRightShiftAssign
  | ampersandAssign | barAssign | caretAssign | logicalAndAssign | logicalOrAssign | nullishAssign
  deriving DecidableEq, Repr

namespace BinaryOp

private def view : BinaryOp → TokenKind × Kind
  | .power => (.power, .asteriskAsteriskToken)
  | .star => (.star, .asteriskToken)
  | .slash => (.slash, .slashToken)
  | .percent => (.percent, .percentToken)
  | .plus => (.plus, .plusToken)
  | .minus => (.minus, .minusToken)
  | .leftShift => (.leftShift, .lessThanLessThanToken)
  | .rightShift => (.rightShift, .greaterThanGreaterThanToken)
  | .unsignedRightShift => (.unsignedRightShift, .greaterThanGreaterThanGreaterThanToken)
  | .less => (.less, .lessThanToken)
  | .greater => (.greater, .greaterThanToken)
  | .lessEqual => (.lessEqual, .lessThanEqualsToken)
  | .greaterEqual => (.greaterEqual, .greaterThanEqualsToken)
  | .kwInstanceof => (.kwInstanceof, .instanceOfKeyword)
  | .kwIn => (.kwIn, .inKeyword)
  | .equalEqual => (.equalEqual, .equalsEqualsToken)
  | .notEqual => (.notEqual, .exclamationEqualsToken)
  | .strictEqual => (.strictEqual, .equalsEqualsEqualsToken)
  | .strictNotEqual => (.strictNotEqual, .exclamationEqualsEqualsToken)
  | .ampersand => (.ampersand, .ampersandToken)
  | .caret => (.caret, .caretToken)
  | .bar => (.bar, .barToken)
  | .logicalAnd => (.logicalAnd, .ampersandAmpersandToken)
  | .logicalOr => (.logicalOr, .barBarToken)
  | .nullish => (.nullish, .questionQuestionToken)
  | .comma => (.comma, .commaToken)
  | .equal => (.equal, .equalsToken)
  | .plusAssign => (.plusAssign, .plusEqualsToken)
  | .minusAssign => (.minusAssign, .minusEqualsToken)
  | .starAssign => (.starAssign, .asteriskEqualsToken)
  | .powerAssign => (.powerAssign, .asteriskAsteriskEqualsToken)
  | .slashAssign => (.slashAssign, .slashEqualsToken)
  | .percentAssign => (.percentAssign, .percentEqualsToken)
  | .leftShiftAssign => (.leftShiftAssign, .lessThanLessThanEqualsToken)
  | .rightShiftAssign => (.rightShiftAssign, .greaterThanGreaterThanEqualsToken)
  | .unsignedRightShiftAssign => (.unsignedRightShiftAssign, .greaterThanGreaterThanGreaterThanEqualsToken)
  | .ampersandAssign => (.ampersandAssign, .ampersandEqualsToken)
  | .barAssign => (.barAssign, .barEqualsToken)
  | .caretAssign => (.caretAssign, .caretEqualsToken)
  | .logicalAndAssign => (.logicalAndAssign, .ampersandAmpersandEqualsToken)
  | .logicalOrAssign => (.logicalOrAssign, .barBarEqualsToken)
  | .nullishAssign => (.nullishAssign, .questionQuestionEqualsToken)

def token (op : BinaryOp) : TokenKind := op.view.1

def kind (op : BinaryOp) : Kind := op.view.2

def all : List BinaryOp := (List.range (nullishAssign.ctorIdx + 1)).map BinaryOp.ofNat

theorem complete (op : BinaryOp) : op ∈ all :=
  List.mem_map.mpr ⟨op.ctorIdx, List.mem_range.mpr (by cases op <;> decide), ofNat_ctorIdx op⟩

theorem distinct : (all.map token).Nodup ∧ (all.map kind).Nodup := by decide +kernel

def node (ctx : Context) (op : BinaryOp) (span : Span) : Node :=
  Node.inContext ctx span op.kind (by cases op <;> exact .nil)

end BinaryOp

def Node.binaryWithToken (ctx : Context) (left operator right : Node) : Node :=
  .inContext ctx ⟨left.span.start, right.span.stop⟩ .binaryExpression
    (.child left (.child operator (.child right .nil)))

def Node.binary (ctx : Context) (left : Node) (op : BinaryOp) (span : Span) (right : Node) : Node :=
  binaryWithToken ctx left (op.node ctx span) right

theorem Node.binary_children (ctx : Context) (left : Node) (op : BinaryOp) (span : Span) (right : Node) :
    (binary ctx left op span right).children = [left, op.node ctx span, right] := rfl

def Node.group (ctx : Context) (span : Span) (expr : Node) : Node :=
  .inContext ctx span .parenthesizedExpression (.child expr .nil)

def Node.conditional (ctx : Context) (test : Node) (question : Span) (yes : Node)
    (colon : Span) (no : Node) : Node :=
  let q := Node.inContext ctx question .questionToken .nil
  let c := Node.inContext ctx colon .colonToken .nil
  .inContext ctx ⟨test.span.start, no.span.stop⟩ .conditionalExpression
    (.child test (.child q (.child yes (.child c (.child no (.derived (.derived .nil)))))))

end Spec.TypeScript.Full
