import Spec.Spine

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

structure Span where
  start : Nat
  stop : Nat

inductive Node where
  | module (body : List Node)
  | expr (value : Node) (span : Span)
  | pass (span : Span)
  | raise (exc cause : Option Node) (span : Span)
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

inductive Value where
  | node (n : Node)
  | nodes (ns : List Node)
  | cmp (op : CmpOperator) (n : Node)
  | args (args keywords : List Node)
  | pair (key : Option Node) (value : Node)
  | pairs (keys : List (Option Node)) (values : List Node)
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

def spineAction (toks : List Tok) (r : Rule) (p q : Nat) (t : PTree Value) : Value :=
  let sp := extra toks p q
  match r with
  | .file => fileAction t
  | .statements => statementsAction t
  | .statement => statementAction t
  | .simple_stmts => simpleStmtsAction t
  | .simple_stmt => simpleStmtAction sp t
  | .pass_stmt => passAction sp t
  | .raise_stmt => raiseAction sp t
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
  | _ => .none

theorem Rule.advances_body (r : Rule) (h : Rule.advances r = true) :
    (Rule.body r).mayStayW Rule.advances = false := by
  cases r <;> decide +kernel

structure Stubs where
  body : Rule → Peg Rule
  leftRec : Rule → Bool
  leader : Rule → Option Rule
  action : List Tok → Rule → Nat → Nat → PTree Value → Value
  advancing : ∀ r, r.isStub = true → Rule.advances r = true → (body r).mayStayW Rule.advances = false

def grammar (s : Stubs) : Grammar Rule Value where
  body := spine s.body
  leftRec r := if r.isStub then s.leftRec r else r.leftRecursive
  leader r := if r.isStub then s.leader r else r.leader
  action toks r p q t := if r.isStub then s.action toks r p q t else spineAction toks r p q t

def noMatchStubs : Stubs where
  body := noMatchBodies
  leftRec _ := false
  leader _ := none
  action _ _ _ _ _ := .none
  advancing _ _ _ := rfl

def stubbedGrammar : Grammar Rule Value := grammar noMatchStubs

def pegenStubs : Stubs where
  body := Rule.body
  leftRec := Rule.leftRecursive
  leader := Rule.leader
  action _ _ _ _ _ := .none
  advancing r _ h := Rule.advances_body r h

def pythonGrammar : Grammar Rule Value := grammar pegenStubs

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

def parseFile (s : Stubs) (src : List Nat) (raw : List Tok) (fuel : Nat) : Option (Outcome Value) :=
  let toks := raw.filter isSignificant
  if endsWithEndOfFile toks then parseRule (grammar s) src toks fuel .file 0 else some .noMatch

end Spec
