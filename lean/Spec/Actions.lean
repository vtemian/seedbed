import Spec.Grammar
import Spec.Lexical.SourceCharacter

namespace Spec

open seedbed_python

abbrev Operator := tree.Operator
abbrev UnaryOperator := tree.UnaryOperator
abbrev BoolOperator := tree.BoolOperator
abbrev CmpOperator := tree.CmpOperator
abbrev ExprContext := tree.ExprContext
inductive Constant where
  | True
  | False
  | None
  | Ellipsis
  | Number
  | Str
  | Bytes

structure Span where
  start : Nat
  stop : Nat

inductive Node where
  | module (body : List Node)
  | expr (value : Node) (span : Span)
  | pass (span : Span)
  | raise (exc cause : Option Node) (span : Span)
  | returnStmt (value : Option Node) (span : Span)
  | breakStmt (span : Span)
  | continueStmt (span : Span)
  | assign (targets : List Node) (value : Node) (span : Span)
  | augAssign (target : Node) (op : Operator) (value : Node) (span : Span)
  | annAssign (target annotation : Node) (value : Option Node) (simple : Nat) (span : Span)
  | globalStmt (count : Nat) (span : Span)
  | nonlocalStmt (count : Nat) (span : Span)
  | deleteStmt (targets : List Node) (span : Span)
  | assertStmt (test : Node) (msg : Option Node) (span : Span)
  | typeAlias (target : Node) (params : List Node) (value : Node) (span : Span)
  | boolOp (op : BoolOperator) (values : List Node) (span : Span)
  | namedExpr (target value : Node) (span : Span)
  | binOp (left : Node) (op : Operator) (right : Node) (span : Span)
  | unaryOp (op : UnaryOperator) (operand : Node) (span : Span)
  | ifExp (test body orelse : Node) (span : Span)
  | await (value : Node) (span : Span)
  | compare (left : Node) (ops : List CmpOperator) (comparators : List Node) (span : Span)
  | call (func : Node) (args keywords : List Node) (span : Span)
  | constant (value : Constant) (span : Span)
  | attribute (value : Node) (attr : Span) (ctx : ExprContext) (span : Span)
  | subscript (value slice : Node) (ctx : ExprContext) (span : Span)
  | starred (value : Node) (ctx : ExprContext) (span : Span)
  | name (ctx : ExprContext) (span : Span)
  | tuple (elts : List Node) (ctx : ExprContext) (span : Span)
  | list (elts : List Node) (ctx : ExprContext) (span : Span)
  | set (elts : List Node) (span : Span)
  | slice (lower upper step : Option Node) (span : Span)
  | dict (keys : List (Option Node)) (values : List Node) (span : Span)
  | comprehension (target iter : Node) (ifs : List Node) (isAsync : Nat) (span : Span)
  | keyword (arg : Option Span) (value : Node) (span : Span)
  | ext (kind : String) (children : List Node) (span : Span)
  | formatted (value : Node) (conversion : Nat) (format : Option Node) (span : Span)
  | interpolation (value : Node) (conversion : Nat) (format : Option Node) (span : Span)
  | arg (annotation : Option Node) (span : Span)
  | arguments (posonly args : List Node) (vararg : Option Node) (kwonly : List Node)
      (kwDefaults : List (Option Node)) (kwarg : Option Node) (defaults : List Node) (span : Span)
  | lambda (args body : Node) (span : Span)
  | importAlias (target : Span) (asname : Option Span) (span : Span)
  | importStmt (names : List Node) (span : Span)
  | importFrom (source : Option Span) (names : List Node) (level : Nat) (span : Span)
  | ifStmt (test : Node) (body orelse : List Node) (span : Span)
  | whileStmt (test : Node) (body orelse : List Node) (span : Span)
  | forStmt (target iter : Node) (body orelse : List Node) (span : Span)
  | asyncForStmt (target iter : Node) (body orelse : List Node) (span : Span)
  | withItem (context : Node) (vars : Option Node) (span : Span)
  | withStmt (items body : List Node) (span : Span)
  | asyncWithStmt (items body : List Node) (span : Span)
  | tryStmt (body handlers orelse finalbody : List Node) (span : Span)
  | tryStarStmt (body handlers orelse finalbody : List Node) (span : Span)
  | exceptHandler (exc : Option Node) (bound : Option Span) (body : List Node) (span : Span)
  | functionDef (ident : Span) (args : Node) (body decorators : List Node) (returns : Option Node)
      (typeParams : List Node) (span : Span)
  | asyncFunctionDef (ident : Span) (args : Node) (body decorators : List Node) (returns : Option Node)
      (typeParams : List Node) (span : Span)
  | classDef (ident : Span) (bases keywords body decorators typeParams : List Node) (span : Span)
  | typeVar (ident : Span) (bound default : Option Node) (span : Span)
  | typeVarTuple (ident : Span) (default : Option Node) (span : Span)
  | paramSpec (ident : Span) (default : Option Node) (span : Span)
  | matchValue (value : Node) (span : Span)
  | matchSingleton (value : Constant) (span : Span)
  | matchStmt (subject : Node) (cases : List Node) (span : Span)
  | matchCase (pattern : Node) (guard : Option Node) (body : List Node) (span : Span)
  | matchSequence (patterns : List Node) (span : Span)
  | matchAs (pattern : Option Node) (bound : Option Span) (span : Span)
  | matchOr (patterns : List Node) (span : Span)
  | matchStar (bound : Option Span) (span : Span)
  | matchMapping (keys patterns : List Node) (rest : Option Span) (span : Span)
  | matchClass (cls : Node) (patterns : List Node) (kwdAttrs : List Span) (kwdPatterns : List Node)
      (span : Span)

inductive Value where
  | node (n : Node)
  | nodes (ns : List Node)
  | cmp (op : CmpOperator) (n : Node)
  | op (o : Operator)
  | args (args keywords : List Node)
  | pair (key : Option Node) (value : Node)
  | pairs (keys : List (Option Node)) (values : List Node)
  | param (arg : Node) (value : Option Node)
  | slashDefaults (plain : List Node) (pairs : List (Node × Option Node))
  | starEtc (vararg : Option Node) (kwonly : List (Node × Option Node)) (kwarg : Option Node)
  | none

def isLayoutKind : TokenKind → Bool
  | .EndOfFile => true
  | .Newline => true
  | .Indent => true
  | .Dedent => true
  | _ => false

def startOf (toks : List Tok) (p : Nat) : Nat :=
  match toks[p]? with
  | some t => t.start
  | none => 0

def lastSolid (toks : List Tok) : Nat → Option Tok
  | 0 => none
  | 1 => toks[0]?
  | m + 2 =>
    match toks[m + 1]? with
    | some t => if isLayoutKind t.kind then lastSolid toks (m + 1) else some t
    | none => lastSolid toks (m + 1)

def extra (toks : List Tok) (p q : Nat) : Span :=
  match lastSolid toks q with
  | some t => ⟨startOf toks p, t.stop⟩
  | none => ⟨startOf toks p, startOf toks p⟩

theorem extra_of_solid {toks : List Tok} {p q : Nat} {t : Tok} (hq : toks[q]? = some t)
    (ht : isLayoutKind t.kind = false) : extra toks p (q + 1) = ⟨startOf toks p, t.stop⟩ := by
  unfold extra
  cases q with
  | zero => simp only [lastSolid, hq]
  | succ m => simp only [lastSolid, hq, ht, Bool.false_eq_true, ↓reduceIte]

def tokSpan (toks : List Tok) (i : Nat) : Span :=
  match toks[i]? with
  | some t => ⟨t.start, t.stop⟩
  | none => ⟨0, 0⟩

def nodesOf : List (PTree Value) → List Node
  | [] => []
  | .val (.node n) :: rest => n :: nodesOf rest
  | _ :: rest => nodesOf rest

def flatten : List (PTree Value) → List Node
  | [] => []
  | .val (.nodes ns) :: rest => ns ++ flatten rest
  | _ :: rest => flatten rest

def seconds : List (PTree Value) → List Node
  | [] => []
  | .seq [_, .val (.node n)] :: rest => n :: seconds rest
  | _ :: rest => seconds rest

def cmpOps : List (PTree Value) → List CmpOperator
  | [] => []
  | .val (.cmp op _) :: rest => op :: cmpOps rest
  | _ :: rest => cmpOps rest

def cmpExprs : List (PTree Value) → List Node
  | [] => []
  | .val (.cmp _ n) :: rest => n :: cmpExprs rest
  | _ :: rest => cmpExprs rest

def binary (sp : Span) (op : Operator) : PTree Value → Value
  | .seq [.val (.node l), .tok _, .val (.node r)] => .node (.binOp l op r sp)
  | _ => .none

def unary (sp : Span) (op : UnaryOperator) : PTree Value → Value
  | .seq [.tok _, .val (.node a)] => .node (.unaryOp op a sp)
  | _ => .none

def passOn : PTree Value → Value
  | .seq [.val v] => v
  | .seq [.empty, .val v] => v
  | .seq [.empty, .alt _ (.val v)] => v
  | _ => .none

def binaryRule (sp : Span) (ops : List Operator) : PTree Value → Value
  | .alt i t =>
    match ops[i]? with
    | some op => binary sp op t
    | none => passOn t
  | _ => .none

def unaryRule (sp : Span) (ops : List UnaryOperator) : PTree Value → Value
  | .alt i t =>
    match ops[i]? with
    | some op => unary sp op t
    | none => passOn t
  | _ => .none

def fileAction : PTree Value → Value
  | .alt 0 (.seq [.opt (some (.val (.nodes ns))), .tok _]) => .node (.module ns)
  | .alt 0 (.seq [.opt none, .tok _]) => .node (.module [])
  | _ => .none

def statementsAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .nodes (flatten items)
  | _ => .none

def statementAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node s)]) => .nodes [s]
  | .alt 1 (.seq [.val v]) => v
  | _ => .none

def simpleStmtsAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node s), .empty, .tok _]) => .nodes [s]
  | .alt 1 (.seq [.list items, .opt _, .tok _]) => .nodes (nodesOf items)
  | _ => .none

def simpleStmtAction (sp : Span) : PTree Value → Value
  | .alt 2 (.seq [.val (.node e)]) => .node (.expr e sp)
  | .alt _ t => passOn t
  | _ => .none

def passAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _]) => .node (.pass sp)
  | _ => .none

def raiseAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a), .opt none]) => .node (.raise (some a) none sp)
  | .alt 0 (.seq [.tok _, .val (.node a), .opt (some (.seq [.tok _, .val (.node b)]))]) =>
    .node (.raise (some a) (some b) sp)
  | .alt 1 (.seq [.tok _]) => .node (.raise none none sp)
  | _ => .none

def starExpressionsAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .list items, .opt _]) => .node (.tuple (a :: seconds items) .Load sp)
  | .alt 1 (.seq [.val (.node a), .tok _]) => .node (.tuple [a] .Load sp)
  | .alt 2 t => passOn t
  | _ => .none

def expressionsAction (sp : Span) : PTree Value → Value :=
  starExpressionsAction sp

def yieldExprAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.node a)]) => .node (.ext "YieldFrom" [a] sp)
  | .alt 1 (.seq [.tok _, .opt none]) => .node (.ext "Yield" [] sp)
  | .alt 1 (.seq [.tok _, .opt (some (.val (.node a)))]) => .node (.ext "Yield" [a] sp)
  | _ => .none

def starNamedExpressionsAction : PTree Value → Value
  | .alt 0 (.seq [.list items, .opt _]) => .nodes (nodesOf items)
  | _ => .none

def starNamedExpressionAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node (.starred a .Load sp)
  | .alt 1 t => passOn t
  | _ => .none

def starExpressionAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node (.starred a .Load sp)
  | .alt 1 t => passOn t
  | _ => .none

def expressionAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .val (.node b), .tok _, .val (.node c)]) =>
    .node (.ifExp b a c sp)
  | .alt 1 t => passOn t
  | .alt 2 t => passOn t
  | _ => .none

def namedExpressionAction : PTree Value → Value
  | .alt 0 t => passOn t
  | .alt 1 (.seq [.val v, .empty]) => v
  | _ => .none

def assignmentExpressionAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, .tok _, .empty, .val (.node b)]) =>
    .node (.namedExpr (.name .Store (tokSpan toks i)) b sp)
  | _ => .none

def boolAction (sp : Span) (op : BoolOperator) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .list items]) => .node (.boolOp op (a :: seconds items) sp)
  | .alt 1 t => passOn t
  | _ => .none

def comparisonAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .list pairs]) => .node (.compare a (cmpOps pairs) (cmpExprs pairs) sp)
  | .alt 1 t => passOn t
  | _ => .none

def compareOperatorAction : PTree Value → Value
  | .alt _ t => passOn t
  | _ => .none

def comparePairAction (op : CmpOperator) : Nat → PTree Value → Value
  | 1, .alt 0 (.seq [.tok _, .val (.node n)]) => .cmp op n
  | 2, .alt 0 (.seq [.tok _, .tok _, .val (.node n)]) => .cmp op n
  | _, _ => .none

def awaitPrimaryAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node (.await a sp)
  | .alt 1 t => passOn t
  | _ => .none

def primaryAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .tok i]) => .node (.attribute a (tokSpan toks i) .Load sp)
  | .alt 1 (.seq [.val (.node a), .val (.node b)]) => .node (.call a [b] [] sp)
  | .alt 2 (.seq [.val (.node a), .tok _, .opt none, .tok _]) => .node (.call a [] [] sp)
  | .alt 2 (.seq [.val (.node a), .tok _, .opt (some (.val (.args xs ks))), .tok _]) =>
    .node (.call a xs ks sp)
  | .alt 3 (.seq [.val (.node a), .tok _, .val (.node b), .tok _]) => .node (.subscript a b .Load sp)
  | .alt 4 t => passOn t
  | _ => .none

def atomAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.name .Load (tokSpan toks i))
  | .alt 1 (.seq [.tok _]) => .node (.constant .True sp)
  | .alt 2 (.seq [.tok _]) => .node (.constant .False sp)
  | .alt 3 (.seq [.tok _]) => .node (.constant .None sp)
  | .alt 5 (.seq [.tok i]) => .node (.constant .Number (tokSpan toks i))
  | .alt 9 (.seq [.tok _]) => .node (.constant .Ellipsis sp)
  | .alt _ t => passOn t
  | _ => .none

def groupAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .alt _ (.val v), .tok _]) => v
  | _ => .none

def altNodes : List (PTree Value) → List Node
  | [] => []
  | .alt _ (.val (.node n)) :: rest => n :: altNodes rest
  | _ :: rest => altNodes rest

def optNode : PTree Value → Option Node
  | .opt (some (.val (.node n))) => some n
  | _ => none

def sliceStep : PTree Value → Option Node
  | .opt (some (.seq [_, d])) => optNode d
  | _ => none

def tupleAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt none, .tok _]) => .node (.tuple [] .Load sp)
  | .alt 0 (.seq [.tok _, .opt (some (.seq [.val (.node y), .tok _, .opt none])), .tok _]) =>
    .node (.tuple [y] .Load sp)
  | .alt 0 (.seq [.tok _, .opt (some (.seq [.val (.node y), .tok _, .opt (some (.val (.nodes zs)))])), .tok _]) =>
    .node (.tuple (y :: zs) .Load sp)
  | _ => .none

def listAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt none, .tok _]) => .node (.list [] .Load sp)
  | .alt 0 (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.list ns .Load sp)
  | _ => .none

def setAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.nodes ns), .tok _]) => .node (.set ns sp)
  | _ => .none

def slicesAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val v, .empty]) => v
  | .alt 1 (.seq [.list items, .opt _]) => .node (.tuple (altNodes items) .Load sp)
  | _ => .none

def pairKeys : List (PTree Value) → List (Option Node)
  | [] => []
  | .val (.pair k _) :: rest => k :: pairKeys rest
  | _ :: rest => pairKeys rest

def pairValues : List (PTree Value) → List Node
  | [] => []
  | .val (.pair _ v) :: rest => v :: pairValues rest
  | _ :: rest => pairValues rest

def dictAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt none, .tok _]) => .node (.dict [] [] sp)
  | .alt 0 (.seq [.tok _, .opt (some (.val (.pairs ks vs))), .tok _]) => .node (.dict ks vs sp)
  | _ => .none

def doubleStarredKvpairsAction : PTree Value → Value
  | .alt 0 (.seq [.list items, .opt _]) => .pairs (pairKeys items) (pairValues items)
  | _ => .none

def doubleStarredKvpairAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .pair none a
  | .alt 1 t => passOn t
  | _ => .none

def kvpairAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .val (.node b)]) => .pair (some a) b
  | _ => .none

def forIfClausesAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .nodes (nodesOf items)
  | _ => .none

def forIfClauseAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.node t), .tok _, .empty, .val (.node i), .list ifs]) =>
    .node (.comprehension t i (seconds ifs) 1 sp)
  | .alt 1 (.seq [.tok _, .val (.node t), .tok _, .empty, .val (.node i), .list ifs]) =>
    .node (.comprehension t i (seconds ifs) 0 sp)
  | _ => .none

def comprehensionBracketAction (kind : String) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e), .val (.nodes gs), .tok _]) => .node (.ext kind (e :: gs) sp)
  | _ => .none

def genexpAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .alt 0 (.val (.node e)), .val (.nodes gs), .tok _]) =>
    .node (.ext "GeneratorExp" (e :: gs) sp)
  | .alt 0 (.seq [.tok _, .alt 1 (.seq [.val (.node e), .empty]), .val (.nodes gs), .tok _]) =>
    .node (.ext "GeneratorExp" (e :: gs) sp)
  | _ => .none

def dictcompAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.pair (some k) v), .val (.nodes gs), .tok _]) =>
    .node (.ext "DictComp" (k :: v :: gs) sp)
  | _ => .none

def sliceAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [a, .tok _, b, c]) => .node (.slice (optNode a) (optNode b) (sliceStep c) sp)
  | .alt 1 t => passOn t
  | _ => .none

def isStarred : Node → Bool
  | .starred _ _ _ => true
  | _ => false

def isKeyword : Node → Bool
  | .keyword _ _ _ => true
  | _ => false

def keywordArgs (ns : List Node) : Value :=
  .args (ns.filter isStarred) (ns.filter isKeyword)

def argumentNode : PTree Value → Option Node
  | .alt 0 (.val (.node n)) => some n
  | .alt 1 (.seq [.alt 0 (.val (.node n)), .empty]) => some n
  | .alt 1 (.seq [.alt 1 (.seq [.val (.node n), .empty]), .empty]) => some n
  | _ => none

def argumentNodes : List (PTree Value) → List Node
  | [] => []
  | t :: rest =>
    match argumentNode t with
    | some n => n :: argumentNodes rest
    | none => argumentNodes rest

def argumentsAction : PTree Value → Value
  | .alt 0 (.seq [.val v, .opt _, .empty]) => v
  | _ => .none

def argsAction : PTree Value → Value
  | .alt 0 (.seq [.list items, .opt none]) => .args (argumentNodes items) []
  | .alt 0 (.seq [.list items, .opt (some (.seq [.tok _, .val (.args ss ks)]))]) =>
    .args (argumentNodes items ++ ss) ks
  | .alt 1 (.seq [.val v]) => v
  | _ => .none

def kwargsAction : PTree Value → Value
  | .alt 0 (.seq [.list a, .tok _, .list b]) => keywordArgs (nodesOf a ++ nodesOf b)
  | .alt 1 (.seq [.list a]) => keywordArgs (nodesOf a)
  | .alt 2 (.seq [.list a]) => keywordArgs (nodesOf a)
  | _ => .none

def starredExpressionAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node (.starred a .Load sp)
  | _ => .none

def kwargOrStarredAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, .tok _, .val (.node b)]) => .node (.keyword (some (tokSpan toks i)) b sp)
  | .alt 1 t => passOn t
  | _ => .none

def kwargOrDoubleStarredAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, .tok _, .val (.node b)]) => .node (.keyword (some (tokSpan toks i)) b sp)
  | .alt 1 (.seq [.tok _, .val (.node a)]) => .node (.keyword none a sp)
  | _ => .none

def Node.start : Node → Nat
  | .name _ sp => sp.start
  | .ext _ _ sp => sp.start
  | .constant _ sp => sp.start
  | _ => 0

def isLetter (b : Nat) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

def prefixEndLoop (src : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | f + 1, e, i =>
    match src[i]? with
    | some b => if i < e && isLetter b then prefixEndLoop src f e (i + 1) else i
    | none => i

def prefixEnd (src : List Nat) (sp : Span) : Nat := prefixEndLoop src (sp.stop + 1) sp.stop sp.start

def prefixHasLoop (src : List Nat) (lower upper : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, e, i =>
    if i < e then
      match src[i]? with
      | some b => if b = lower || b = upper then true else prefixHasLoop src lower upper f e (i + 1)
      | none => false
    else false

def prefixHas (src : List Nat) (sp : Span) (lower upper : Nat) : Bool :=
  prefixHasLoop src lower upper (sp.stop + 1) (prefixEnd src sp) sp.start

def stringKind (src : List Nat) (sp : Span) : Constant :=
  if prefixHas src sp 98 66 then .Bytes else .Str

def contentRange (src : List Nat) (sp : Span) : Span :=
  let op := prefixEnd src sp
  let nothing : Span := ⟨sp.stop, sp.stop⟩
  if sp.stop > src.length || op ≥ sp.stop then nothing
  else
    match src[op]? with
    | none => nothing
    | some quote =>
      let triple := sp.stop ≥ op + 6 && src[op + 1]? == some quote && src[op + 2]? == some quote
      let w := if triple then 3 else 1
      if sp.stop < op + 2 * w then nothing else ⟨op + w, sp.stop - w⟩

def continuationWidth (src : List Nat) (i e : Nat) : Nat :=
  if src[i]? != some 92 || i + 1 ≥ e then 0
  else
    match src[i + 1]? with
    | some 10 => 2
    | some 13 => if i + 2 < e && src[i + 2]? == some 10 then 3 else 2
    | _ => 0

def textEmptyLoop (src : List Nat) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, i =>
    if i < e then
      if continuationWidth src i e = 0 then false else textEmptyLoop src e f (i + continuationWidth src i e)
    else true

def textIsEmpty (src : List Nat) (sp : Span) (raw : Bool) : Bool :=
  if sp.stop > src.length then false
  else if raw then decide (sp.start ≥ sp.stop)
  else textEmptyLoop src sp.stop (sp.stop + 1) sp.start

def plainIsEmpty (src : List Nat) (sp : Span) : Bool :=
  textIsEmpty src (contentRange src sp) (prefixHas src sp 114 82)

def escapeEnd (src : List Nat) (i e : Nat) (raw named : Bool) : Nat × Bool :=
  if i + 1 ≥ e then (e, named)
  else
    match src[i + 1]? with
    | some 123 => (i + 1, named)
    | some 125 => (i + 1, named)
    | some 78 => if !raw && i + 2 < e && src[i + 2]? == some 123 then (i + 3, true) else (i + 2, named)
    | _ => (i + 2, named)

def lastPairLoop (src : List Nat) (e : Nat) (raw : Bool) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, last => last
  | f + 1, i, named, last =>
    if i < e && e ≤ src.length then
      match src[i]? with
      | none => last
      | some byte =>
        if byte = 125 && named then lastPairLoop src e raw f (i + 1) false (i + 1)
        else if byte = 123 || byte = 125 then
          let j := if e - i ≥ 2 then i + 2 else e
          lastPairLoop src e raw f j named j
        else if byte = 92 then
          lastPairLoop src e raw f (escapeEnd src i e raw named).1 (escapeEnd src i e raw named).2 last
        else lastPairLoop src e raw f (i + 1) named last
    else last

def trimmedRange (src : List Nat) (sp : Span) (raw : Bool) : Span :=
  let last := lastPairLoop src sp.stop raw (sp.stop + 1) sp.start false sp.start
  if last > sp.start && last < sp.stop && textIsEmpty src ⟨last, sp.stop⟩ raw then ⟨sp.start, last⟩ else sp

def nodeValues (src : List Nat) (raw : Bool) (values : List Node) : Node → List Node
  | .constant c sp =>
    if textIsEmpty src sp raw then values else values ++ [.constant c (trimmedRange src sp raw)]
  | .ext "JoinedStr" vs _ => values ++ vs
  | n => values ++ [n]

def joinedValues (src : List Nat) (raw : Bool) (nodes : List Node) : List Node :=
  nodes.foldl (nodeValues src raw) []

structure Item where
  node : Node
  lit : Option (Constant × Span)
  empty : Bool

def litOf : Node → Option (Constant × Span)
  | .constant c sp => some (c, sp)
  | _ => none

def nodeItem (n : Node) : Item := ⟨n, litOf n, false⟩

def partItems (src : List Nat) (items : List Item) : Node → List Item
  | .constant c sp => items ++ [⟨.constant c sp, some (c, sp), plainIsEmpty src sp⟩]
  | .ext "JoinedStr" vs _ => items ++ vs.map nodeItem
  | n => items ++ [nodeItem n]

def runEndLoop (items : List Item) : Nat → Nat → Nat
  | 0, e => e
  | f + 1, e => if e < items.length && ((items[e]?).bind Item.lit).isSome then runEndLoop items f (e + 1) else e

def runEnd (items : List Item) (from_ : Nat) : Nat :=
  if ((items[from_]?).bind Item.lit).isNone then from_ + 1 else runEndLoop items items.length (from_ + 1)

def allEmpty (items : List Item) (from_ upto : Nat) : Bool :=
  ((items.drop from_).take (upto - from_)).all Item.empty

def foldRun (items : List Item) (from_ upto : Nat) (values : List Node) : List Node :=
  match items[from_]? with
  | none => values
  | some first =>
    match first.lit with
    | none => values ++ [first.node]
    | some (k, fsp) =>
      if allEmpty items from_ upto then values
      else if upto = from_ + 1 then values ++ [first.node]
      else
        let stop := match (items[upto - 1]?).bind Item.lit with
          | some (_, lsp) => lsp.stop
          | none => fsp.stop
        values ++ [.constant k ⟨fsp.start, stop⟩]

def foldItemsLoop (items : List Item) : Nat → Nat → List Node → List Node
  | 0, _, values => values
  | f + 1, i, values =>
    if i < items.length then foldItemsLoop items f (runEnd items i) (foldRun items i (runEnd items i) values)
    else values

def foldItems (items : List Item) : List Node := foldItemsLoop items items.length 0 []

def isJoined : Node → Bool
  | .ext "JoinedStr" _ _ => true
  | _ => false

def firstKind : Node → Constant
  | .constant c _ => c
  | _ => .Str

def concatenateStrings (src : List Nat) (sp : Span) (parts : List Node) : Node :=
  if parts.any isJoined then
    .ext "JoinedStr" (foldItems (parts.foldl (partItems src) [])) sp
  else
    match parts with
    | [one] => one
    | first :: _ => .constant (firstKind first) sp
    | [] => .constant .Str sp

def stringAction (src : List Nat) (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.constant (stringKind src (tokSpan toks i)) (tokSpan toks i))
  | _ => .none

def annotatedRhsAction : PTree Value → Value
  | .alt _ t => passOn t
  | _ => .none

def fstringMiddleAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.val v]) => v
  | .alt 1 (.seq [.tok i]) => .node (.constant .Str (tokSpan toks i))
  | _ => .none

def fstringFormatSpecAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.constant .Str (tokSpan toks i))
  | .alt 1 (.seq [.val v]) => v
  | _ => .none

def fstringConversionAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok i]) => .node (.name .Load (tokSpan toks i))
  | _ => .none

def fstringAction (src : List Nat) (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok s, .list items, .tok _]) =>
    .node (.ext "JoinedStr"
      (joinedValues src (prefixHas src (tokSpan toks s) 114 82) (nodesOf items)) sp)
  | _ => .none

def enclosingRawLoop (src : List Nat) (toks : List Tok) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, i, depth =>
    if i > 0 && i ≤ toks.length then
      match toks[i - 1]? with
      | none => false
      | some t =>
        if t.kind = .FstringEnd || t.kind = .TstringEnd then enclosingRawLoop src toks f (i - 1) (depth + 1)
        else if t.kind = .FstringStart || t.kind = .TstringStart then
          if depth = 0 then prefixHas src ⟨t.start, t.stop⟩ 114 82
          else enclosingRawLoop src toks f (i - 1) (depth - 1)
        else enclosingRawLoop src toks f (i - 1) depth
    else false

def enclosingRaw (src : List Nat) (toks : List Tok) (p : Nat) : Bool :=
  enclosingRawLoop src toks (p + 1) p 0

def conversionScalar (code first : Nat) : Nat :=
  if code ∈ [0xAA, 0x1D43, 0x2090, 0xFF41, 0x1D41A, 0x1D44E, 0x1D482, 0x1D4B6, 0x1D4EA,
      0x1D51E, 0x1D552, 0x1D586, 0x1D5BA, 0x1D5EE, 0x1D622, 0x1D656, 0x1D68A] then 97
  else if code ∈ [0x2B3, 0x1D63, 0xFF52, 0x1D42B, 0x1D45F, 0x1D493, 0x1D4C7, 0x1D4FB,
      0x1D52F, 0x1D563, 0x1D597, 0x1D5CB, 0x1D5FF, 0x1D633, 0x1D667, 0x1D69B] then 114
  else if code ∈ [0x17F, 0x2E2, 0x209B, 0xFF53, 0x1D42C, 0x1D460, 0x1D494, 0x1D4C8, 0x1D4FC,
      0x1D530, 0x1D564, 0x1D598, 0x1D5CC, 0x1D600, 0x1D634, 0x1D668, 0x1D69C] then 115
  else first

def conversionLetter (src : List Nat) (start : Nat) : Nat × Nat :=
  let first := src.getD start 0
  if first < 128 then (first, 1)
  else
    match Lexical.decode (src.drop start) with
    | some (code, width) => (conversionScalar code first, width)
    | none => (first, 1)

def conversionCodeAt (src : List Nat) (start : Nat) : Nat :=
  if start < src.length then (conversionLetter src start).1 else 4294967295

def isSome' : PTree Value → Bool
  | .opt (some _) => true
  | _ => false

def conversionCode (src : List Nat) (conv format : Option Node) (debug : Bool) : Nat :=
  match conv with
  | some c => conversionCodeAt src c.start
  | none =>
    match format with
    | some _ => 4294967295
    | none => if debug then 114 else 4294967295

def after (src : List Nat) (i : Nat) : Nat := if i < src.length then i + 1 else i

def debugEnd (src : List Nat) (toks : List Tok) (close : Nat) (conv format : Option Node) : Nat :=
  match conv with
  | some c => c.start
  | none =>
    match format with
    | some f => after src f.start
    | none => (tokSpan toks close).stop

def fieldNode (src : List Nat) (toks : List Tok) (sp : Span) (v : Node) (debug : Bool)
    (conv format : Option Node) (close : Nat) : Node :=
  let formatted := Node.formatted v (conversionCode src conv format debug) format sp
  if debug then
    let stop := debugEnd src toks close conv format
    .ext "JoinedStr" [.constant .Str ⟨after src sp.start, stop - 1⟩, formatted] ⟨sp.start, stop⟩
  else formatted

def fstringFieldAction (src : List Nat) (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node v), eq, conv, format, .tok close]) =>
    .node (fieldNode src toks sp v (isSome' eq) (optNode conv) (optNode format) close)
  | _ => .none

def templatePartItems (items : List Item) : Node → List Item
  | .ext "TemplateStr" vs _ => items ++ vs.map nodeItem
  | n => items ++ [nodeItem n]

def concatenateTemplates (sp : Span) (parts : List Node) : Node :=
  .ext "TemplateStr" (foldItems (parts.foldl templatePartItems [])) sp

structure PairScan where
  index : Nat
  named : Bool
  last : Nat

def pairStep (src : List Nat) (e : Nat) (raw : Bool) (sc : PairScan) : PairScan :=
  let byte := (src[sc.index]?).getD 0
  if byte = 125 && sc.named then ⟨sc.index + 1, false, sc.index + 1⟩
  else if byte = 123 || byte = 125 then
    let j := if e - sc.index ≥ 2 then sc.index + 2 else e
    ⟨j, sc.named, j⟩
  else if byte = 92 then
    ⟨(escapeEnd src sc.index e raw sc.named).1, (escapeEnd src sc.index e raw sc.named).2, sc.last⟩
  else ⟨sc.index + 1, sc.named, sc.last⟩

def addPieces (total extra : Nat) : Nat :=
  if total ≥ 2 || extra ≥ 2 then 2 else if total + extra ≥ 2 then 2 else total + extra

def pieceLoop (src : List Nat) (e : Nat) (raw : Bool) : Nat → PairScan → Nat → Nat → Nat × Nat
  | 0, _, start, count => (start, count)
  | f + 1, sc, start, count =>
    if sc.index < e && e ≤ src.length then
      let next := pairStep src e raw sc
      if next.last > start then
        pieceLoop src e raw f next next.last
          (addPieces count (if textIsEmpty src ⟨start, next.last⟩ raw then 0 else 1))
      else pieceLoop src e raw f next start count
    else (start, count)

def pieceCount (src : List Nat) (sp : Span) (raw : Bool) : Nat :=
  let r := pieceLoop src sp.stop raw (sp.stop + 1) ⟨sp.start, false, sp.start⟩ sp.start 0
  if r.1 < sp.stop && !textIsEmpty src ⟨r.1, sp.stop⟩ raw then addPieces r.2 1 else r.2

def textPieces (src : List Nat) (raw : Bool) : List Node → Nat → Nat
  | [], total => total
  | .constant _ sp :: rest, total => textPieces src raw rest (addPieces total (pieceCount src sp raw))
  | _ :: _, _ => 0

def fullFormatSpecAction (src : List Nat) (toks : List Tok) (p : Nat) (sp : Span) :
    PTree Value → Value
  | .alt 0 (.seq [.tok _, .list items]) =>
    if textPieces src (enclosingRaw src toks p) (nodesOf items) 0 ≥ 2 then .node (.constant .Str sp)
    else
      .node (.ext "JoinedStr"
        (foldItems ((joinedValues src (enclosingRaw src toks p) (nodesOf items)).map nodeItem)) sp)
  | _ => .none

def tstringAction (src : List Nat) (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok s, .list items, .tok _]) =>
    .node (.ext "TemplateStr"
      (joinedValues src (prefixHas src (tokSpan toks s) 114 82) (nodesOf items)) sp)
  | _ => .none

def stringsAction (src : List Nat) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .node (concatenateStrings src sp (altNodes items))
  | .alt 1 (.seq [.list items]) => .node (concatenateTemplates sp (nodesOf items))
  | _ => .none

def tstringFullFormatSpecAction (src : List Nat) (toks : List Tok) (p : Nat) (sp : Span) :
    PTree Value → Value
  | .alt 0 (.seq [.tok _, .list items]) =>
    if textPieces src (enclosingRaw src toks p) (nodesOf items) 0 ≥ 2 then .node (.constant .Str sp)
    else
      .node (.ext "JoinedStr"
        (foldItems ((joinedValues src (enclosingRaw src toks p) (nodesOf items)).map nodeItem)) sp)
  | _ => .none

def interpolationNode (src : List Nat) (toks : List Tok) (sp : Span) (v : Node) (debug : Bool)
    (conv format : Option Node) (close : Nat) : Node :=
  let interpolated := Node.interpolation v (conversionCode src conv format debug) format sp
  if debug then
    let stop := debugEnd src toks close conv format
    .ext "JoinedStr" [.constant .Str ⟨after src sp.start, stop - 1⟩, interpolated] ⟨sp.start, stop⟩
  else interpolated

def tstringFieldAction (src : List Nat) (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node v), eq, conv, format, .tok close]) =>
    .node (interpolationNode src toks sp v (isSome' eq) (optNode conv) (optNode format) close)
  | _ => .none

def pairOf : PTree Value → Option (Node × Option Node)
  | .val (.param a d) => some (a, d)
  | _ => none

def pairsOf : List (PTree Value) → List (Node × Option Node)
  | [] => []
  | t :: rest =>
    match pairOf t with
    | some p => p :: pairsOf rest
    | none => pairsOf rest

def namesOf (ps : List (Node × Option Node)) : List Node := ps.map (fun p => p.1)

def defaultsOf (ps : List (Node × Option Node)) : List Node := ps.filterMap (fun p => p.2)

def starParts : PTree Value → Option Node × List (Node × Option Node) × Option Node
  | .opt (some (.val (.starEtc v k w))) => (v, k, w)
  | _ => (none, [], none)

def argumentsNode (sp : Span) (without slashPlain : List Node)
    (slashPairs : List (Node × Option Node)) (plain : List Node)
    (pairs : List (Node × Option Node)) (star : PTree Value) : Node :=
  let parts := starParts star
  .arguments (without ++ slashPlain ++ namesOf slashPairs) (plain ++ namesOf pairs) parts.1
    (namesOf parts.2.1) (parts.2.1.map (fun p => p.2)) parts.2.2
    (defaultsOf slashPairs ++ defaultsOf pairs) sp

def lambdaParametersAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.nodes a), .list b, .list c, d]) =>
    .node (argumentsNode sp a [] [] (nodesOf b) (pairsOf c) d)
  | .alt 1 (.seq [.val (.slashDefaults a ps), .list b, d]) =>
    .node (argumentsNode sp [] a ps [] (pairsOf b) d)
  | .alt 2 (.seq [.list a, .list b, d]) =>
    .node (argumentsNode sp [] [] [] (nodesOf a) (pairsOf b) d)
  | .alt 3 (.seq [.list a, d]) => .node (argumentsNode sp [] [] [] [] (pairsOf a) d)
  | .alt 4 (.seq [d]) => .node (argumentsNode sp [] [] [] [] [] (.opt (some d)))
  | _ => .none

def lambdaSlashNoDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.list a, .tok _, .tok _]) => .nodes (nodesOf a)
  | .alt 1 (.seq [.list a, .tok _, .empty]) => .nodes (nodesOf a)
  | _ => .none

def lambdaSlashWithDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.list a, .list b, .tok _, .tok _]) => .slashDefaults (nodesOf a) (pairsOf b)
  | .alt 1 (.seq [.list a, .list b, .tok _, .empty]) => .slashDefaults (nodesOf a) (pairsOf b)
  | _ => .none

def lambdaStarEtcAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a), .list b, k]) => .starEtc (some a) (pairsOf b) (optNode k)
  | .alt 1 (.seq [.tok _, .tok _, .list b, k]) => .starEtc none (pairsOf b) (optNode k)
  | .alt 2 (.seq [.val (.node k)]) => .starEtc none [] (some k)
  | _ => .none

def lambdaKwdsAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node a
  | _ => .none

def lambdaParamNoDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _]) => .node a
  | .alt 1 (.seq [.val (.node a), .empty]) => .node a
  | _ => .none

def lambdaParamWithDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .val (.node d), .tok _]) => .param a (some d)
  | .alt 1 (.seq [.val (.node a), .val (.node d), .empty]) => .param a (some d)
  | _ => .none

def lambdaParamMaybeDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), d, .tok _]) => .param a (optNode d)
  | .alt 1 (.seq [.val (.node a), d, .empty]) => .param a (optNode d)
  | _ => .none

def lambdaParamAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _]) => .node (.arg none sp)
  | _ => .none

def lambdaParamsAction : PTree Value → Value
  | .alt 0 (.seq [.val v]) => v
  | _ => .none

def paramSlashNoDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.list a, .tok _, .tok _]) => .nodes (nodesOf a)
  | .alt 1 (.seq [.list a, .tok _, .empty]) => .nodes (nodesOf a)
  | _ => .none

def paramSlashWithDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.list a, .list b, .tok _, .tok _]) => .slashDefaults (nodesOf a) (pairsOf b)
  | .alt 1 (.seq [.list a, .list b, .tok _, .empty]) => .slashDefaults (nodesOf a) (pairsOf b)
  | _ => .none

def starEtcAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a), .list b, k]) => .starEtc (some a) (pairsOf b) (optNode k)
  | .alt 1 (.seq [.tok _, .val (.node a), .list b, k]) => .starEtc (some a) (pairsOf b) (optNode k)
  | .alt 2 (.seq [.tok _, .tok _, .list b, k]) => .starEtc none (pairsOf b) (optNode k)
  | .alt 3 (.seq [.val (.node k)]) => .starEtc none [] (some k)
  | _ => .none

def paramNoDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .opt none]) => .node a
  | .alt 1 (.seq [.val (.node a), .opt none, .empty]) => .node a
  | _ => .none

def paramWithDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .val (.node d), .tok _, .opt none]) => .param a (some d)
  | .alt 1 (.seq [.val (.node a), .val (.node d), .opt none, .empty]) => .param a (some d)
  | _ => .none

def paramMaybeDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), d, .tok _, .opt none]) => .param a (optNode d)
  | .alt 1 (.seq [.val (.node a), d, .opt none, .empty]) => .param a (optNode d)
  | _ => .none

def paramAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt none]) => .node (.arg none sp)
  | .alt 0 (.seq [.tok _, .opt (some (.val (.node a)))]) => .node (.arg (some a) sp)
  | _ => .none

def paramStarAnnotationAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a)]) => .node (.arg (some a) sp)
  | _ => .none

def annotationAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e)]) => .node e
  | _ => .none

def defaultAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e)]) => .node e
  | _ => .none

def lambdefAction (toks : List Tok) (p : Nat) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt (some (.val (.node a))), .tok _, .val (.node b)]) =>
    .node (.lambda a b sp)
  | .alt 0 (.seq [.tok _, .opt none, .tok _, .val (.node b)]) =>
    .node (.lambda (.arguments [] [] none [] [] none [] (extra toks (p + 1) (p + 1))) b sp)
  | _ => .none

def starTargetsAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val v, .empty]) => v
  | .alt 1 (.seq [.val (.node a), .list items, .opt _]) =>
    .node (.tuple (a :: seconds items) .Store sp)
  | _ => .none

def starTargetsListSeqAction : PTree Value → Value
  | .alt 0 (.seq [.list items, .opt _]) => .nodes (nodesOf items)
  | _ => .none

def starTargetsTupleSeqAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .list items, .opt _]) => .nodes (a :: seconds items)
  | .alt 1 (.seq [.val (.node a), .tok _]) => .nodes [a]
  | _ => .none

def starTargetAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .seq [.empty, .val (.node a)]]) => .node (.starred a .Store sp)
  | .alt 1 t => passOn t
  | _ => .none

def targetWithStarAtomAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .tok i, .empty]) =>
    .node (.attribute a (tokSpan toks i) .Store sp)
  | .alt 1 (.seq [.val (.node a), .tok _, .val (.node b), .tok _, .empty]) =>
    .node (.subscript a b .Store sp)
  | .alt 2 t => passOn t
  | _ => .none

def starAtomAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.name .Store (tokSpan toks i))
  | .alt 1 (.seq [.tok _, .val (.node a), .tok _]) => .node a
  | .alt 2 (.seq [.tok _, .opt none, .tok _]) => .node (.tuple [] .Store sp)
  | .alt 2 (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.tuple ns .Store sp)
  | .alt 3 (.seq [.tok _, .opt none, .tok _]) => .node (.list [] .Store sp)
  | .alt 3 (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.list ns .Store sp)
  | _ => .none

def singleTargetAction (toks : List Tok) : PTree Value → Value
  | .alt 0 t => passOn t
  | .alt 1 (.seq [.tok i]) => .node (.name .Store (tokSpan toks i))
  | .alt 2 (.seq [.tok _, .val (.node a), .tok _]) => .node a
  | _ => .none

def attributeSubscriptAction (toks : List Tok) (sp : Span) (ctx : ExprContext) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .tok i, .empty]) =>
    .node (.attribute a (tokSpan toks i) ctx sp)
  | .alt 1 (.seq [.val (.node a), .tok _, .val (.node b), .tok _, .empty]) =>
    .node (.subscript a b ctx sp)
  | _ => .none

def singleSubscriptAttributeTargetAction (toks : List Tok) (sp : Span) : PTree Value → Value :=
  attributeSubscriptAction toks sp .Store

def tPrimaryAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .tok i, .empty]) =>
    .node (.attribute a (tokSpan toks i) .Load sp)
  | .alt 1 (.seq [.val (.node a), .tok _, .val (.node b), .tok _, .empty]) =>
    .node (.subscript a b .Load sp)
  | .alt 2 (.seq [.val (.node a), .val (.node b), .empty]) => .node (.call a [b] [] sp)
  | .alt 3 (.seq [.val (.node a), .tok _, .opt none, .tok _, .empty]) => .node (.call a [] [] sp)
  | .alt 3 (.seq [.val (.node a), .tok _, .opt (some (.val (.args xs ks))), .tok _, .empty]) =>
    .node (.call a xs ks sp)
  | .alt 4 (.seq [.val v, .empty]) => v
  | _ => .none

def delTargetAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 2 t => passOn t
  | t => attributeSubscriptAction toks sp .Del t

def delTAtomAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.name .Del (tokSpan toks i))
  | .alt 1 (.seq [.tok _, .val (.node a), .tok _]) => .node a
  | .alt 2 (.seq [.tok _, .opt none, .tok _]) => .node (.tuple [] .Del sp)
  | .alt 2 (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.tuple ns .Del sp)
  | .alt 3 (.seq [.tok _, .opt none, .tok _]) => .node (.list [] .Del sp)
  | .alt 3 (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.list ns .Del sp)
  | _ => .none

def firsts : List (PTree Value) → List Node
  | [] => []
  | .seq [.val (.node n), _] :: rest => n :: firsts rest
  | _ :: rest => firsts rest

def returnStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .opt none]) => .node (.returnStmt none sp)
  | .alt 0 (.seq [.tok _, .opt (some (.val (.node a)))]) => .node (.returnStmt (some a) sp)
  | _ => .none

def breakStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _]) => .node (.breakStmt sp)
  | _ => .none

def continueStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _]) => .node (.continueStmt sp)
  | _ => .none

def augassignOperators : List Operator :=
  [.Add, .Sub, .Mult, .MatMult, .Div, .Mod, .BitAnd, .BitOr, .BitXor, .LShift, .RShift, .Pow,
    .FloorDiv]

def augassignAction : PTree Value → Value
  | .alt i (.seq [.tok _]) =>
    match augassignOperators[i]? with
    | some o => .op o
    | none => .none
  | _ => .none

def annotationValue : PTree Value → Option (Option Node)
  | .opt none => some none
  | .opt (some (.seq [.tok _, .val (.node c)])) => some (some c)
  | _ => none

def assignmentAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, .tok _, .val (.node b), v]) =>
    match annotationValue v with
    | some c => .node (.annAssign (.name .Store (tokSpan toks i)) b c 1 sp)
    | none => .none
  | .alt 1 (.seq [.alt 0 (.seq [.tok _, .val (.node a), .tok _]), .tok _, .val (.node b), v]) =>
    match annotationValue v with
    | some c => .node (.annAssign a b c 0 sp)
    | none => .none
  | .alt 1 (.seq [.alt 1 (.val (.node a)), .tok _, .val (.node b), v]) =>
    match annotationValue v with
    | some c => .node (.annAssign a b c 0 sp)
    | none => .none
  | .alt 2 (.seq [.list items, .val (.node b), .empty, .opt none]) =>
    .node (.assign (firsts items) b sp)
  | .alt 3 (.seq [.val (.node a), .val (.op o), .empty, .val (.node c)]) =>
    .node (.augAssign a o c sp)
  | _ => .none

def globalStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .list items]) => .node (.globalStmt items.length sp)
  | _ => .none

def nonlocalStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .list items]) => .node (.nonlocalStmt items.length sp)
  | _ => .none

def delStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.nodes ns), .empty]) => .node (.deleteStmt ns sp)
  | _ => .none

def yieldStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node y)]) => .node (.expr y sp)
  | _ => .none

def assertStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node a), .opt none]) => .node (.assertStmt a none sp)
  | .alt 0 (.seq [.tok _, .val (.node a), .opt (some (.seq [.tok _, .val (.node b)]))]) =>
    .node (.assertStmt a (some b) sp)
  | _ => .none

def typeParamsAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.nodes ns), .tok _]) => .nodes ns
  | _ => .none

def typeParamAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, b, d]) => .node (.typeVar (tokSpan toks i) (optNode b) (optNode d) sp)
  | .alt 1 (.seq [.tok _, .tok i, d]) => .node (.typeVarTuple (tokSpan toks i) (optNode d) sp)
  | .alt 2 (.seq [.tok _, .tok i, d]) => .node (.paramSpec (tokSpan toks i) (optNode d) sp)
  | _ => .none

def typeParamDefaultAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e)]) => .node e
  | _ => .none

def numberAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.constant .Number (tokSpan toks i))
  | _ => .none

def signedNumberAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i]) => .node (.constant .Number (tokSpan toks i))
  | .alt 1 (.seq [.tok _, .tok i]) =>
    .node (.unaryOp .USub (.constant .Number (tokSpan toks i)) sp)
  | _ => .none

def signedRealNumberAction (sp : Span) : PTree Value → Value
  | .alt 0 t => passOn t
  | .alt 1 t => unary sp .USub t
  | _ => .none

def literalExprAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val v, .empty]) => v
  | .alt 1 t => passOn t
  | .alt 2 t => passOn t
  | .alt 3 (.seq [.tok _]) => .node (.constant .None sp)
  | .alt 4 (.seq [.tok _]) => .node (.constant .True sp)
  | .alt 5 (.seq [.tok _]) => .node (.constant .False sp)
  | _ => .none

def literalPatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node n), .empty]) => .node (.matchValue n sp)
  | .alt 1 (.seq [.val (.node n)]) => .node (.matchValue n sp)
  | .alt 2 (.seq [.val (.node n)]) => .node (.matchValue n sp)
  | .alt 3 (.seq [.tok _]) => .node (.matchSingleton .None sp)
  | .alt 4 (.seq [.tok _]) => .node (.matchSingleton .True sp)
  | .alt 5 (.seq [.tok _]) => .node (.matchSingleton .False sp)
  | _ => .none

def matchStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node s), .tok _, .tok _, .tok _, .list cs, .tok _]) =>
    .node (.matchStmt s (nodesOf cs) sp)
  | _ => .none

def subjectExprAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .opt none]) => .node (.tuple [a] .Load sp)
  | .alt 0 (.seq [.val (.node a), .tok _, .opt (some (.val (.nodes ns)))]) =>
    .node (.tuple (a :: ns) .Load sp)
  | .alt 1 t => passOn t
  | _ => .none

def caseBlockAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node p), .opt none, .tok _, .val (.nodes b)]) =>
    .node (.matchCase p none b sp)
  | .alt 0 (.seq [.tok _, .val (.node p), .opt (some (.val (.node g))), .tok _, .val (.nodes b)]) =>
    .node (.matchCase p (some g) b sp)
  | _ => .none

def guardAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e)]) => .node e
  | _ => .none

def patternsAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.nodes ns)]) => .node (.matchSequence ns sp)
  | .alt 1 t => passOn t
  | _ => .none

def patternAction : PTree Value → Value
  | .alt _ t => passOn t
  | _ => .none

def asPatternAction (toks : List Tok) (q : Nat) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node p), .tok _, .val (.node _)]) =>
    .node (.matchAs (some p) (some (tokSpan toks (q - 1))) sp)
  | _ => .none

def orPatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.list items]) =>
    match nodesOf items with
    | [n] => .node n
    | ns => .node (.matchOr ns sp)
  | _ => .none

def capturePatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node (.name _ nm))]) => .node (.matchAs none (some nm) sp)
  | _ => .none

def patternCaptureTargetAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.empty, .tok i, .empty]) => .node (.name .Store (tokSpan toks i))
  | _ => .none

def wildcardPatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .empty]) => .node (.matchAs none none sp)
  | _ => .none

def valuePatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .empty]) => .node (.matchValue a sp)
  | _ => .none

def attrAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node a), .tok _, .tok i]) => .node (.attribute a (tokSpan toks i) .Load sp)
  | _ => .none

def nameOrAttrAction (toks : List Tok) : PTree Value → Value
  | .alt 0 t => passOn t
  | .alt 1 (.seq [.tok i]) => .node (.name .Load (tokSpan toks i))
  | _ => .none

def groupPatternAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val v, .tok _]) => v
  | _ => .none

def sequencePatternAction (sp : Span) : PTree Value → Value
  | .alt _ (.seq [.tok _, .opt none, .tok _]) => .node (.matchSequence [] sp)
  | .alt _ (.seq [.tok _, .opt (some (.val (.nodes ns))), .tok _]) => .node (.matchSequence ns sp)
  | _ => .none

def openSequencePatternAction : PTree Value → Value
  | .alt 0 (.seq [.val (.node p), .tok _, .opt none]) => .nodes [p]
  | .alt 0 (.seq [.val (.node p), .tok _, .opt (some (.val (.nodes ns)))]) => .nodes (p :: ns)
  | _ => .none

def maybeSequencePatternAction : PTree Value → Value
  | .alt 0 (.seq [.list items, .opt _]) => .nodes (nodesOf items)
  | _ => .none

def starPatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node (.name _ nm))]) => .node (.matchStar (some nm) sp)
  | .alt 1 (.seq [.tok _, .val _]) => .node (.matchStar none sp)
  | _ => .none

def presentNodes : List (Option Node) → List Node
  | [] => []
  | some n :: rest => n :: presentNodes rest
  | none :: rest => presentNodes rest

def keywordNames : List (Option Node) → List Span
  | [] => []
  | some (.name _ nm) :: rest => nm :: keywordNames rest
  | _ :: rest => keywordNames rest

def restIndex : PTree Value → Nat → Nat
  | .opt (some (.tok c)), _ => c - 1
  | _, r => r - 1

def mappingPatternAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _]) => .node (.matchMapping [] [] none sp)
  | .alt 1 (.seq [.tok _, .val (.node _), o, .tok r]) =>
    .node (.matchMapping [] [] (some (tokSpan toks (restIndex o r))) sp)
  | .alt 2 (.seq [.tok _, .val (.pairs ks vs), .tok _, .val (.node _), o, .tok r]) =>
    .node (.matchMapping (presentNodes ks) vs (some (tokSpan toks (restIndex o r))) sp)
  | .alt 3 (.seq [.tok _, .val (.pairs ks vs), .opt _, .tok _]) =>
    .node (.matchMapping (presentNodes ks) vs none sp)
  | _ => .none

def itemsPatternAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .pairs (pairKeys items) (pairValues items)
  | _ => .none

def keyValuePatternAction : PTree Value → Value
  | .alt 0 (.seq [.alt _ (.val (.node k)), .tok _, .val (.node p)]) => .pair (some k) p
  | _ => .none

def doubleStarPatternAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node n)]) => .node n
  | _ => .none

def classPatternAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node c), .tok _, .tok _]) => .node (.matchClass c [] [] [] sp)
  | .alt 1 (.seq [.val (.node c), .tok _, .val (.nodes ps), .opt _, .tok _]) =>
    .node (.matchClass c ps [] [] sp)
  | .alt 2 (.seq [.val (.node c), .tok _, .val (.pairs ks vs), .opt _, .tok _]) =>
    .node (.matchClass c [] (keywordNames ks) vs sp)
  | .alt 3 (.seq [.val (.node c), .tok _, .val (.nodes ps), .tok _, .val (.pairs ks vs), .opt _,
      .tok _]) =>
    .node (.matchClass c ps (keywordNames ks) vs sp)
  | _ => .none

def positionalPatternsAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .nodes (nodesOf items)
  | _ => .none

def keywordPatternAction (toks : List Tok) : PTree Value → Value
  | .alt 0 (.seq [.tok i, .tok _, .val (.node p)]) =>
    .pair (some (.name .Load (tokSpan toks i))) p
  | _ => .none

def typeAliasAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok i, .opt none, .tok _, .val (.node b)]) =>
    .node (.typeAlias (.name .Store (tokSpan toks i)) [] b sp)
  | .alt 0 (.seq [.tok _, .tok i, .opt (some (.val (.nodes ps))), .tok _, .val (.node b)]) =>
    .node (.typeAlias (.name .Store (tokSpan toks i)) ps b sp)
  | _ => .none

def importStmtAction : PTree Value → Value
  | .alt _ t => passOn t
  | _ => .none

def importNameAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.nodes ns)]) => .node (.importStmt ns sp)
  | _ => .none

def dotCount : List (PTree Value) → Nat
  | [] => 0
  | .alt 0 _ :: rest => 1 + dotCount rest
  | .alt 1 _ :: rest => 3 + dotCount rest
  | _ :: rest => dotCount rest

def importFromAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .list dots, .val (.node (.name _ msp)), .tok _, .val (.nodes ns)]) =>
    .node (.importFrom (some msp) ns (dotCount dots) sp)
  | .alt 1 (.seq [.tok _, .list dots, .tok _, .val (.nodes ns)]) =>
    .node (.importFrom none ns (dotCount dots) sp)
  | _ => .none

def importFromTargetsAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.nodes ns), .opt _, .tok _]) => .nodes ns
  | .alt 1 (.seq [.val (.nodes ns), .empty]) => .nodes ns
  | .alt 2 (.seq [.tok i]) => .nodes [.importAlias (tokSpan toks i) none sp]
  | _ => .none

def importFromAsNamesAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .nodes (nodesOf items)
  | _ => .none

def asnameOf (toks : List Tok) : PTree Value → Option (Option Span)
  | .opt none => some none
  | .opt (some (.seq [.tok _, .tok j])) => some (some (tokSpan toks j))
  | _ => none

def importFromAsNameAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok i, z]) =>
    match asnameOf toks z with
    | some a => .node (.importAlias (tokSpan toks i) a sp)
    | none => .none
  | _ => .none

def dottedAsNameAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node (.name _ nsp)), z]) =>
    match asnameOf toks z with
    | some a => .node (.importAlias nsp a sp)
    | none => .none
  | _ => .none

def dottedNameAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node _), .tok _, .tok _]) => .node (.name .Load sp)
  | .alt 1 (.seq [.tok _]) => .node (.name .Load sp)
  | _ => .none

def compoundStmtAction : PTree Value → Value
  | .alt _ t => passOn t
  | _ => .none

def blockAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.nodes ns), .tok _]) => .nodes ns
  | .alt 1 (.seq [.val (.nodes ns)]) => .nodes ns
  | _ => .none

def middles : List (PTree Value) → List Node
  | [] => []
  | .seq [_, .val (.node n), _] :: rest => n :: middles rest
  | _ :: rest => middles rest

def decoratorsAction : PTree Value → Value
  | .alt 0 (.seq [.list items]) => .nodes (middles items)
  | _ => .none

def ifStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node t), .tok _, .val (.nodes b), .val (.node e)]) =>
    .node (.ifStmt t b [e] sp)
  | .alt 1 (.seq [.tok _, .val (.node t), .tok _, .val (.nodes b), .opt none]) =>
    .node (.ifStmt t b [] sp)
  | .alt 1 (.seq [.tok _, .val (.node t), .tok _, .val (.nodes b), .opt (some (.val (.nodes c)))]) =>
    .node (.ifStmt t b c sp)
  | _ => .none

def elseBlockAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.nodes b)]) => .nodes b
  | _ => .none

def whileStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node t), .tok _, .val (.nodes b), .opt none]) =>
    .node (.whileStmt t b [] sp)
  | .alt 0 (.seq [.tok _, .val (.node t), .tok _, .val (.nodes b), .opt (some (.val (.nodes c)))]) =>
    .node (.whileStmt t b c sp)
  | _ => .none

def orelseOf : PTree Value → Option (List Node)
  | .opt none => some []
  | .opt (some (.val (.nodes c))) => some c
  | _ => none

def forStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node t), .tok _, .empty, .val (.node i), .tok _, _,
      .val (.nodes b), o]) =>
    match orelseOf o with
    | some c => .node (.forStmt t i b c sp)
    | none => .none
  | .alt 1 (.seq [.tok _, .tok _, .val (.node t), .tok _, .empty, .val (.node i), .tok _, _,
      .val (.nodes b), o]) =>
    match orelseOf o with
    | some c => .node (.asyncForStmt t i b c sp)
    | none => .none
  | _ => .none

def withStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .list items, _, .tok _, .tok _, _, .val (.nodes b)]) =>
    .node (.withStmt (nodesOf items) b sp)
  | .alt 1 (.seq [.tok _, .list items, .tok _, _, .val (.nodes b)]) =>
    .node (.withStmt (nodesOf items) b sp)
  | .alt 2 (.seq [.tok _, .tok _, .tok _, .list items, _, .tok _, .tok _, .val (.nodes b)]) =>
    .node (.asyncWithStmt (nodesOf items) b sp)
  | .alt 3 (.seq [.tok _, .tok _, .list items, .tok _, _, .val (.nodes b)]) =>
    .node (.asyncWithStmt (nodesOf items) b sp)
  | _ => .none

def withItemAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.val (.node e), .tok _, .val (.node t), .empty]) =>
    .node (.withItem e (some t) sp)
  | .alt 1 (.seq [.val (.node e)]) => .node (.withItem e none sp)
  | _ => .none

def tryStmtAction (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.nodes b), .val (.nodes f)]) =>
    .node (.tryStmt b [] [] f sp)
  | .alt 1 (.seq [.tok _, .tok _, .val (.nodes b), .list hs, o, f]) =>
    match orelseOf o, orelseOf f with
    | some e, some g => .node (.tryStmt b (nodesOf hs) e g sp)
    | _, _ => .none
  | .alt 2 (.seq [.tok _, .tok _, .val (.nodes b), .list hs, o, f]) =>
    match orelseOf o, orelseOf f with
    | some e, some g => .node (.tryStarStmt b (nodesOf hs) e g sp)
    | _, _ => .none
  | _ => .none

def exceptBlockAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .val (.node e), .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) none b sp)
  | .alt 1 (.seq [.tok _, .val (.node e), .tok _, .tok j, .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) (some (tokSpan toks j)) b sp)
  | .alt 2 (.seq [.tok _, .val (.node e), .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) none b sp)
  | .alt 3 (.seq [.tok _, .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler none none b sp)
  | _ => .none

def exceptStarBlockAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.node e), .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) none b sp)
  | .alt 1 (.seq [.tok _, .tok _, .val (.node e), .tok _, .tok j, .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) (some (tokSpan toks j)) b sp)
  | .alt 2 (.seq [.tok _, .tok _, .val (.node e), .tok _, .val (.nodes b)]) =>
    .node (.exceptHandler (some e) none b sp)
  | _ => .none

def returnsOf : PTree Value → Option (Option Node)
  | .opt none => some none
  | .opt (some (.seq [.tok _, .val (.node e)])) => some (some e)
  | _ => none

def paramsOf (toks : List Tok) (i : Nat) : PTree Value → Option Node
  | .opt none => some (.arguments [] [] none [] [] none [] (extra toks (i + 1) (i + 1)))
  | .opt (some (.val (.node a))) => some a
  | _ => none

def functionDefRawAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok n, tp, .tok l, ps, .tok _, rt, .tok _, _, .val (.nodes b)]) =>
    match orelseOf tp, paramsOf toks l ps, returnsOf rt with
    | some t, some a, some r => .node (.functionDef (tokSpan toks n) a b [] r t sp)
    | _, _, _ => .none
  | .alt 1 (.seq [.tok _, .tok _, .tok n, tp, .tok l, ps, .tok _, rt, .tok _, _, .val (.nodes b)]) =>
    match orelseOf tp, paramsOf toks l ps, returnsOf rt with
    | some t, some a, some r => .node (.asyncFunctionDef (tokSpan toks n) a b [] r t sp)
    | _, _, _ => .none
  | _ => .none

def classArgumentsOf : PTree Value → Option (List Node × List Node)
  | .opt none => some ([], [])
  | .opt (some (.seq [.tok _, .opt none, .tok _])) => some ([], [])
  | .opt (some (.seq [.tok _, .opt (some (.val (.args ss ks))), .tok _])) => some (ss, ks)
  | _ => none

def classDefRawAction (toks : List Tok) (sp : Span) : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok n, tp, g, .tok _, .val (.nodes b)]) =>
    match orelseOf tp, classArgumentsOf g with
    | some t, some (bs, ks) => .node (.classDef (tokSpan toks n) bs ks b [] t sp)
    | _, _ => .none
  | _ => .none

def withDecorators (ds : List Node) : Node → Value
  | .functionDef n a b _ r t sp => .node (.functionDef n a b ds r t sp)
  | .asyncFunctionDef n a b _ r t sp => .node (.asyncFunctionDef n a b ds r t sp)
  | .classDef n bs ks b _ t sp => .node (.classDef n bs ks b ds t sp)
  | _ => .none

def decoratedDefinitionAction : PTree Value → Value
  | .alt 0 (.seq [.val (.nodes ds), .val (.node r)]) => withDecorators ds r
  | .alt 1 t => passOn t
  | _ => .none

def finallyBlockAction : PTree Value → Value
  | .alt 0 (.seq [.tok _, .tok _, .val (.nodes b)]) => .nodes b
  | _ => .none

def spineAction (src : List Nat) (toks : List Tok) (r : Rule) (p q : Nat) (t : PTree Value) : Value :=
  let sp := extra toks p q
  match r with
  | .file => fileAction t
  | .statements => statementsAction t
  | .statement => statementAction t
  | .simple_stmts => simpleStmtsAction t
  | .simple_stmt => simpleStmtAction sp t
  | .pass_stmt => passAction sp t
  | .raise_stmt => raiseAction sp t
  | .return_stmt => returnStmtAction sp t
  | .break_stmt => breakStmtAction sp t
  | .continue_stmt => continueStmtAction sp t
  | .augassign => augassignAction t
  | .global_stmt => globalStmtAction sp t
  | .nonlocal_stmt => nonlocalStmtAction sp t
  | .del_stmt => delStmtAction sp t
  | .yield_stmt => yieldStmtAction sp t
  | .assert_stmt => assertStmtAction sp t
  | .type_alias => typeAliasAction toks sp t
  | .assignment => assignmentAction toks sp t
  | .expressions => expressionsAction sp t
  | .yield_expr => yieldExprAction sp t
  | .star_expressions => starExpressionsAction sp t
  | .star_expression => starExpressionAction sp t
  | .star_named_expressions => starNamedExpressionsAction t
  | .star_named_expression => starNamedExpressionAction sp t
  | .expression => expressionAction sp t
  | .named_expression => namedExpressionAction t
  | .assignment_expression => assignmentExpressionAction toks sp t
  | .disjunction => boolAction sp .Or t
  | .conjunction => boolAction sp .And t
  | .inversion => unaryRule sp [.Not] t
  | .comparison => comparisonAction sp t
  | .bitwise_or => binaryRule sp [.BitOr] t
  | .bitwise_xor => binaryRule sp [.BitXor] t
  | .bitwise_and => binaryRule sp [.BitAnd] t
  | .shift_expr => binaryRule sp [.LShift, .RShift] t
  | .sum => binaryRule sp [.Add, .Sub] t
  | .term => binaryRule sp [.Mult, .Div, .FloorDiv, .Mod, .MatMult] t
  | .factor => unaryRule sp [.UAdd, .USub, .Invert] t
  | .power => binaryRule sp [.Pow] t
  | .await_primary => awaitPrimaryAction sp t
  | .primary => primaryAction toks sp t
  | .atom => atomAction toks sp t
  | .group => groupAction t
  | .tuple => tupleAction sp t
  | .list => listAction sp t
  | .set => setAction sp t
  | .slices => slicesAction sp t
  | .slice => sliceAction sp t
  | .dict => dictAction sp t
  | .double_starred_kvpairs => doubleStarredKvpairsAction t
  | .double_starred_kvpair => doubleStarredKvpairAction t
  | .kvpair => kvpairAction t
  | .for_if_clauses => forIfClausesAction t
  | .for_if_clause => forIfClauseAction sp t
  | .listcomp => comprehensionBracketAction "ListComp" sp t
  | .setcomp => comprehensionBracketAction "SetComp" sp t
  | .genexp => genexpAction sp t
  | .dictcomp => dictcompAction sp t
  | .arguments => argumentsAction t
  | .args => argsAction t
  | .kwargs => kwargsAction t
  | .starred_expression => starredExpressionAction sp t
  | .kwarg_or_starred => kwargOrStarredAction toks sp t
  | .kwarg_or_double_starred => kwargOrDoubleStarredAction toks sp t
  | .string => stringAction src toks t
  | .strings => stringsAction src sp t
  | .annotated_rhs => annotatedRhsAction t
  | .fstring => fstringAction src toks sp t
  | .fstring_middle => fstringMiddleAction toks t
  | .fstring_format_spec => fstringFormatSpecAction toks t
  | .fstring_conversion => fstringConversionAction toks t
  | .fstring_full_format_spec => fullFormatSpecAction src toks p sp t
  | .fstring_replacement_field => fstringFieldAction src toks sp t
  | .tstring => tstringAction src toks sp t
  | .tstring_middle => fstringMiddleAction toks t
  | .tstring_format_spec => fstringFormatSpecAction toks t
  | .tstring_full_format_spec => tstringFullFormatSpecAction src toks p sp t
  | .tstring_replacement_field => tstringFieldAction src toks sp t
  | .tstring_format_spec_replacement_field => fstringFieldAction src toks sp t
  | .lambdef => lambdefAction toks p sp t
  | .lambda_params => lambdaParamsAction t
  | .lambda_parameters => lambdaParametersAction sp t
  | .lambda_slash_no_default => lambdaSlashNoDefaultAction t
  | .lambda_slash_with_default => lambdaSlashWithDefaultAction t
  | .lambda_star_etc => lambdaStarEtcAction t
  | .lambda_kwds => lambdaKwdsAction t
  | .lambda_param_no_default => lambdaParamNoDefaultAction t
  | .lambda_param_with_default => lambdaParamWithDefaultAction t
  | .lambda_param_maybe_default => lambdaParamMaybeDefaultAction t
  | .lambda_param => lambdaParamAction sp t
  | .params => lambdaParamsAction t
  | .parameters => lambdaParametersAction sp t
  | .slash_no_default => paramSlashNoDefaultAction t
  | .slash_with_default => paramSlashWithDefaultAction t
  | .star_etc => starEtcAction t
  | .kwds => lambdaKwdsAction t
  | .param_no_default | .param_no_default_star_annotation => paramNoDefaultAction t
  | .param_with_default => paramWithDefaultAction t
  | .param_maybe_default => paramMaybeDefaultAction t
  | .param => paramAction sp t
  | .param_star_annotation => paramStarAnnotationAction sp t
  | .annotation | .star_annotation => annotationAction t
  | .default => defaultAction t
  | .star_targets => starTargetsAction sp t
  | .star_targets_list_seq => starTargetsListSeqAction t
  | .star_targets_tuple_seq => starTargetsTupleSeqAction t
  | .star_target => starTargetAction sp t
  | .target_with_star_atom => targetWithStarAtomAction toks sp t
  | .star_atom => starAtomAction toks sp t
  | .single_target => singleTargetAction toks t
  | .single_subscript_attribute_target => singleSubscriptAttributeTargetAction toks sp t
  | .t_primary => tPrimaryAction toks sp t
  | .t_lookahead => .none
  | .del_targets => starTargetsListSeqAction t
  | .del_target => delTargetAction toks sp t
  | .del_t_atom => delTAtomAction toks sp t
  | .compare_op_bitwise_or_pair => compareOperatorAction t
  | .eq_bitwise_or => comparePairAction .Eq 1 t
  | .noteq_bitwise_or => comparePairAction .NotEq 1 t
  | .lte_bitwise_or => comparePairAction .LtE 1 t
  | .lt_bitwise_or => comparePairAction .Lt 1 t
  | .gte_bitwise_or => comparePairAction .GtE 1 t
  | .gt_bitwise_or => comparePairAction .Gt 1 t
  | .notin_bitwise_or => comparePairAction .NotIn 2 t
  | .in_bitwise_or => comparePairAction .In 1 t
  | .isnot_bitwise_or => comparePairAction .IsNot 2 t
  | .is_bitwise_or => comparePairAction .Is 1 t
  | .import_stmt => importStmtAction t
  | .import_name => importNameAction sp t
  | .import_from => importFromAction sp t
  | .import_from_targets => importFromTargetsAction toks sp t
  | .import_from_as_names => importFromAsNamesAction t
  | .import_from_as_name => importFromAsNameAction toks sp t
  | .dotted_as_names => importFromAsNamesAction t
  | .dotted_as_name => dottedAsNameAction toks sp t
  | .dotted_name => dottedNameAction sp t
  | .type_params => typeParamsAction t
  | .type_param_seq => starNamedExpressionsAction t
  | .type_param => typeParamAction toks sp t
  | .type_param_bound | .type_param_default | .type_param_starred_default =>
    typeParamDefaultAction t
  | .compound_stmt => compoundStmtAction t
  | .block => blockAction t
  | .decorators => decoratorsAction t
  | .if_stmt => ifStmtAction sp t
  | .elif_stmt => ifStmtAction sp t
  | .else_block => elseBlockAction t
  | .while_stmt => whileStmtAction sp t
  | .for_stmt => forStmtAction sp t
  | .with_stmt => withStmtAction sp t
  | .with_item => withItemAction sp t
  | .try_stmt => tryStmtAction sp t
  | .except_block => exceptBlockAction toks sp t
  | .except_star_block => exceptStarBlockAction toks sp t
  | .finally_block => finallyBlockAction t
  | .function_def => decoratedDefinitionAction t
  | .class_def => decoratedDefinitionAction t
  | .function_def_raw => functionDefRawAction toks sp t
  | .class_def_raw => classDefRawAction toks sp t
  | .literal_pattern => literalPatternAction sp t
  | .literal_expr => literalExprAction sp t
  | .complex_number => binaryRule sp [.Add, .Sub] t
  | .signed_number => signedNumberAction toks sp t
  | .signed_real_number => signedRealNumberAction sp t
  | .real_number | .imaginary_number => numberAction toks t
  | .match_stmt => matchStmtAction sp t
  | .subject_expr => subjectExprAction sp t
  | .case_block => caseBlockAction sp t
  | .guard => guardAction t
  | .patterns => patternsAction sp t
  | .pattern => patternAction t
  | .as_pattern => asPatternAction toks q sp t
  | .or_pattern => orPatternAction sp t
  | .closed_pattern => patternAction t
  | .capture_pattern => capturePatternAction sp t
  | .pattern_capture_target => patternCaptureTargetAction toks t
  | .wildcard_pattern => wildcardPatternAction sp t
  | .value_pattern => valuePatternAction sp t
  | .attr => attrAction toks sp t
  | .name_or_attr => nameOrAttrAction toks t
  | .group_pattern => groupPatternAction t
  | .sequence_pattern => sequencePatternAction sp t
  | .open_sequence_pattern => openSequencePatternAction t
  | .maybe_sequence_pattern => maybeSequencePatternAction t
  | .maybe_star_pattern => patternAction t
  | .star_pattern => starPatternAction sp t
  | .mapping_pattern => mappingPatternAction toks sp t
  | .items_pattern => itemsPatternAction t
  | .key_value_pattern => keyValuePatternAction t
  | .double_star_pattern => doubleStarPatternAction t
  | .class_pattern => classPatternAction sp t
  | .positional_patterns => positionalPatternsAction t
  | .keyword_patterns => itemsPatternAction t
  | .keyword_pattern => keywordPatternAction toks t
  | .func_type_comment => .none

theorem Rule.advances_body (r : Rule) (h : Rule.advances r = true) :
    (Rule.body r).mayStayW Rule.advances = false := by
  cases r <;> decide +kernel

def pythonGrammar : Grammar Rule Value where
  body := Rule.body
  leftRec := Rule.leftRecursive
  leader := Rule.leader
  action := spineAction

def fuelBound (tokens : Nat) : Nat := (tokens + 1) * Rule.count

def isSignificant (t : Tok) : Bool :=
  match t.kind with
  | .Comment => false
  | .NonLogicalNewline => false
  | .ByteOrderMark => false
  | _ => true

def endsWithEndOfFile (toks : List Tok) : Bool :=
  match toks.getLast? with
  | some t => decide (t.kind = .EndOfFile)
  | none => false

def parseFile (src : List Nat) (raw : List Tok) (fuel : Nat) : Option (Outcome Value) :=
  let toks := raw.filter isSignificant
  if endsWithEndOfFile toks then parseRule pythonGrammar src toks fuel .file 0 else some .noMatch

end Spec
