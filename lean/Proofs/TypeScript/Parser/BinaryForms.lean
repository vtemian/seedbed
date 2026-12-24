import Proofs.TypeScript.Parser.Cut
import Proofs.TypeScript.Parser.Gather

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

def Level.rule : Level → Rule
  | .Shift => .shift
  | .Multiplicative => .multiplicative

def Level.label : Level → String
  | .Shift => "right"
  | .Multiplicative => "divide"

def Level.kind : Level → TokenKind
  | .Shift => .rightShift
  | .Multiplicative => .slash

def Level.shape : Level → Shape Node
  | .Shift => .greaterThanGreaterThanToken
  | .Multiplicative => .slashToken

def Level.target : Level → Call Value → Context → Nat → Reply Node
  | .Shift => fun call => call .shift
  | .Multiplicative => fun call => call .multiplicative

def Level.operand : Level → Call Value → Context → Nat → Reply Node
  | .Shift => fun call => call .multiplicative
  | .Multiplicative => fun call => call .left_hand_side

def operatorReply (l : Level) (src : Source) (ctx : Context) (depth pos : Nat) : Reply Token :=
  eval (owner := l.rule) src (run grammar src depth) ctx pos (tok l.kind)

def pairReply (l : Level) (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Token × Node) :=
  markReply l.rule l.label pos
    (bindReply (operatorReply l src ctx depth pos) fun op q =>
     bindReply (cutReply q (l.operand (run grammar src depth) ctx q)) fun right stop =>
     .hit (op, right) stop {})

def binaryNode (l : Level) (left : Node) (pair : Token × Node) : Node :=
  .mk ⟨left.span.start, pair.2.span.stop⟩
    (.binaryExpression left (.mk pair.1.span l.shape) pair.2)

def restReply (l : Level) (src : Source) (ctx : Context) (depth pos n : Nat)
    (left : Node) : Reply Node :=
  bindReply (gather (pairReply l src ctx depth) pos n) fun rest stop =>
    .hit (rest.foldl (binaryNode l) left) stop {}

def chainReply (l : Level) (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  bindReply (markReply l.rule "operand" pos (l.operand (run grammar src depth) ctx pos)) fun base q =>
    restReply l src ctx depth q (src.length - q + 1) base

end seedbed_typescript.parser.binary
