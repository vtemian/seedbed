import Proofs.Parser.Basic
import Spec.Actions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def specTok (t : token.Token) : Spec.Tok := ⟨t.kind, t.range.start.val, t.range.«end».val⟩

def specToks (toks : alloc.vec.Vec token.Token) : List Spec.Tok := toks.val.map specTok

def specSrc (src : Slice U8) : List Nat := src.val.map (fun b => b.val)

def specSpan (r : text.TextRange) : Spec.Span := ⟨r.start.val, r.«end».val⟩

def meaning (nodes : List tree.Node) : Nat → tree.NodeId → Option Spec.Node
  | 0, _ => none
  | k + 1, id =>
    match nodes[id.val]? with
    | none => none
    | some n =>
      let sp := specSpan n.range
      let one := meaning nodes k
      let many := fun (ids : alloc.vec.Vec tree.NodeId) => ids.val.mapM one
      match n.kind with
      | .Module body => (many body).map .module
      | .Expr v => (one v).map (fun e => .expr e sp)
      | .Pass => some (.pass sp)
      | .Raise exc cause => do
        let a ← exc.mapM one
        let c ← cause.mapM one
        pure (.raise a c sp)
      | .BoolOp op values => (many values).map (fun vs => .boolOp op vs sp)
      | .NamedExpr t v => do pure (.namedExpr (← one t) (← one v) sp)
      | .BinOp l op r => do pure (.binOp (← one l) op (← one r) sp)
      | .UnaryOp op v => (one v).map (fun e => .unaryOp op e sp)
      | .IfExp t b o => do pure (.ifExp (← one t) (← one b) (← one o) sp)
      | .Await v => (one v).map (fun e => .await e sp)
      | .Compare l ops cs => do pure (.compare (← one l) ops.val (← many cs) sp)
      | .Call f args kws => do pure (.call (← one f) (← many args) (← many kws) sp)
      | .Constant c => some (.constant c sp)
      | .Attribute v attr ctx => (one v).map (fun e => .attribute e (specSpan attr) ctx sp)
      | .Subscript v sl ctx => do pure (.subscript (← one v) (← one sl) ctx sp)
      | .Starred v ctx => (one v).map (fun e => .starred e ctx sp)
      | .Name ctx => some (.name ctx sp)
      | .Tuple elts ctx => (many elts).map (fun es => .tuple es ctx sp)

def Means (nodes : List tree.Node) (id : tree.NodeId) (n : Spec.Node) : Prop :=
  ∃ k, meaning nodes k id = some n

def Agrees (nodes : List tree.Node) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Spec.Outcome Spec.Value → Prop
  | .Ok none, .noMatch => True
  | .Ok (some hit), .matched v q => hit.«end».val = q ∧ ∃ n, v = .node n ∧ Means nodes hit.value n
  | .Err (.TooDeep _), _ => True
  | .Err .TooLarge, _ => True
  | .Err .InvalidSyntax, .error => True
  | _, _ => False

end seedbed_python.parser
