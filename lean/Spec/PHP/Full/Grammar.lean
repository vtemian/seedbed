namespace Spec.PHP.Full

structure Production where
  lhs : Nat
  rhs : List Nat
  overrideSymbol : Option Nat
  deriving DecidableEq, Repr

inductive Associativity where
  | left | right | nonassoc | precedence
  deriving DecidableEq, Repr

structure Priority where
  level : Nat
  assoc : Associativity
  deriving DecidableEq, Repr

structure Grammar where
  rule : Nat → Option Production
  priority : Nat → Option Priority
  terminal : Nat → Option Nat

def firstNonterminal := 185

def Production.prioritySymbol (p : Production) : Option Nat :=
  p.overrideSymbol <|> p.rhs.reverse.find? (· < firstNonterminal)

inductive Decision where
  | shift | reduce | reject | unresolved
  deriving DecidableEq, Repr

def resolve (rule lookahead : Priority) : Decision :=
  if rule.level < lookahead.level then .shift
  else if lookahead.level < rule.level then .reduce
  else match lookahead.assoc with
    | .left => .reduce
    | .right => .shift
    | .nonassoc => .reject
    | .precedence => .unresolved

def Grammar.conflict (g : Grammar) (rule lookahead : Nat) : Decision :=
  let op := (g.rule rule).bind Production.prioritySymbol
  match op.bind g.priority, g.priority lookahead with
  | some a, some b => resolve a b
  | _, _ => .unresolved

structure Terminal where
  symbol : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Tree where
  | leaf (t : Terminal)
  | node (rule : Nat) (children : List Tree)
  deriving Repr

mutual
  inductive Derives (g : Grammar) : Nat → Tree → List Terminal → Prop where
    | leaf (t : Terminal) (h : t.symbol < firstNonterminal) :
        Derives g t.symbol (.leaf t) [t]
    | node {n : Nat} {p : Production} {ts : List Tree} {input : List Terminal}
        (rule : g.rule n = some p) (children : Forest g p.rhs ts input) :
        Derives g p.lhs (.node n ts) input

  inductive Forest (g : Grammar) : List Nat → List Tree → List Terminal → Prop where
    | nil : Forest g [] [] []
    | cons {x : Nat} {xs : List Nat} {t : Tree} {ts : List Tree} {a b : List Terminal}
        (head : Derives g x t a) (tail : Forest g xs ts b) :
        Forest g (x :: xs) (t :: ts) (a ++ b)
end

theorem Forest.arity {g : Grammar} {rhs : List Nat} {ts : List Tree} {input : List Terminal}
    (h : Forest g rhs ts input) : ts.length = rhs.length := by
  cases h with
  | nil => rfl
  | cons _ rest => exact congrArg Nat.succ (Forest.arity rest)
termination_by ts.length
decreasing_by simp

end Spec.PHP.Full
