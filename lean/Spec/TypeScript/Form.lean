import Spec.TypeScript.Inventory
import Spec.TypeScript.NameRole
import Spec.TypeScript.Scope

namespace Spec.TypeScript.Initial

def enabled (r : Rule) (a : Alternative r) (ctx : Context) : Bool :=
  r.alts.any fun entry => entry.label == a.val && match entry.modes with
    | .both => true
    | .ts => decide (ctx.mode = .ts)
    | .tsx => decide (ctx.mode = .tsx)

inductive MalformedKind where
  | name | privateName | number | string | template
  deriving DecidableEq, Repr

inductive Form (Out : Rule → Type) (owner : Rule) : Type → Type 1 where
  | here : Form Out owner Nat
  | context : Form Out owner Context
  | source : Form Out owner Source
  | peek (goal : Goal) : Form Out owner Token
  | numberAhead : Form Out owner Unit
  | stringAhead : Form Out owner (List Nat)
  | malformedToken : Form Out owner MalformedKind
  | tok (goal : Goal) (kind : TokenKind) : Form Out owner Token
  | name (goal : Goal) (role : NameRole) : Form Out owner Token
  | ref (r : Rule) : Form Out owner (Out r)
  | within {α} (scope : Scope) (a : Form Out owner α) : Form Out owner α
  | seq {α β} (a : Form Out owner α) (b : Form Out owner β) : Form Out owner (α × β)
  | scopedSeq {α β} (scope : α → Scope) (a : Form Out owner α) (b : Form Out owner β) :
      Form Out owner (α × β)
  | suffix {α β} (allow : Context → α → Bool) (head : Form Out owner α)
      (tail : Form Out owner β) : Form Out owner (α × Option β)
  | map {α β} (f : α → β) (a : Form Out owner α) : Form Out owner β
  | tag {α} (name : Alternative owner) (a : Form Out owner α) : Form Out owner α
  | guard {α} (f : Context → α → Bool) (a : Form Out owner α) : Form Out owner α
  | validate {α} (issue : Context → α → Option Nat) (a : Form Out owner α) : Form Out owner α
  | choice {α} (a b : Form Out owner α) : Form Out owner α
  | look {α} (a : Form Out owner α) : Form Out owner Unit
  | observe {α} (a : Form Out owner α) : Form Out owner α
  | attempt {α} (a : Form Out owner α) : Form Out owner α
  | cut {α} (a : Form Out owner α) : Form Out owner α
  | many {α} (a : Form Out owner α) : Form Out owner (List α)
  | through {α} (done : α → Bool) (a : Form Out owner α) : Form Out owner (List α)

def Form.mapWithContext {Out owner α β} (build : Context → α → β) (a : Form Out owner α) :
    Form Out owner β :=
  .map (fun (ctx, x) => build ctx x) (.seq .context a)

scoped infixr:65 " ⋄ " => Form.seq

def tok {Out r} (kind : TokenKind) : Form Out r Token := .tok .normal kind

def opt {Out r α} (a : Form Out r α) : Form Out r (Option α) :=
  .choice (.map some a) (.map (fun _ => none) .here)

abbrev Grammar.body (Out : Rule → Type) (r : Rule) := Form Out r (Out r)

abbrev Grammar (Out : Rule → Type) := (r : Rule) → Option (Grammar.body Out r)

def action {Out : Rule → Type} {r : Rule} {α : Type} (a : Alternative r)
    (build : α → Out r) (children : Form Out r α) : Grammar.body Out r :=
  .tag a (.map build children)

structure Mark where
  rule : Rule
  label : String
  start : Nat
  stop : Nat
  deriving DecidableEq

structure Derivation where
  tokens : List Token := []
  marks : List Mark := []
  deriving DecidableEq

def Derivation.append (a b : Derivation) : Derivation :=
  ⟨a.tokens ++ b.tokens, a.marks ++ b.marks⟩

inductive Failure where
  | miss
  | lexical (error : Diagnostic)
  | syntaxError (pos : Nat)
  | pending (rule : Rule)
  | exhausted
  | noProgress
  deriving DecidableEq

inductive Reply (α : Type) where
  | hit (value : α) (next : Nat) (trace : Derivation)
  | fail (reason : Failure)
  deriving DecidableEq

abbrev Call (Out : Rule → Type) := (r : Rule) → Context → Nat → Reply (Out r)

end Spec.TypeScript.Initial
