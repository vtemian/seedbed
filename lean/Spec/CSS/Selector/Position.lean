import Spec.CSS.Identifier
import Spec.CSS.Stream

namespace Spec.CSS.Selector

inductive Atom where
  | skip | space | ident | star | bar | dot | id | brackets | nesting | colon | function | combinator | other
  deriving DecidableEq, Repr

inductive Position where
  | start | relative | gap | typeName | universal | compound | dot | colon | doubleColon
  | localName | bar | namedBar | column | invalid
  deriving DecidableEq, Repr

def selectorDelim (c : Nat) : Atom :=
  if c = 42 then .star
  else if c = 124 then .bar
  else if c = 46 then .dot
  else if c = 38 then .nesting
  else if c = 43 ∨ c = 62 ∨ c = 126 then .combinator
  else .other

def atom (src : Source) (t : Token) : Atom :=
  match t.kind with
  | .comment | .bom => .skip
  | .whitespace => .space
  | .ident => .ident
  | .idHash => .id
  | .openBracket => .brackets
  | .colon => .colon
  | .function => .function
  | .delim => selectorDelim (peek src t.start).value
  | _ => .other

def beginCompound : Atom → Position
  | .ident => .typeName
  | .star => .universal
  | .bar => .localName
  | .id | .brackets | .nesting => .compound
  | .dot => .dot
  | .colon => .colon
  | _ => .invalid

def Position.shift : Position → Atom → Position
  | p, .skip => p
  | .start, .space => .start
  | .relative, .space => .relative
  | .relative, .combinator | .gap, .combinator => .start
  | .relative, .bar | .gap, .bar | .universal, .bar => .bar
  | .gap, .space => .gap
  | .start, s | .relative, s | .gap, s => beginCompound s
  | .typeName, .bar => .namedBar
  | .compound, .bar => .column
  | .typeName, .space | .universal, .space | .compound, .space => .gap
  | .typeName, .combinator | .universal, .combinator | .compound, .combinator => .start
  | .typeName, .ident | .typeName, .star | .universal, .ident | .universal, .star
  | .compound, .ident | .compound, .star => .invalid
  | .typeName, s | .universal, s | .compound, s => beginCompound s
  | .bar, .bar | .namedBar, .bar | .column, .bar => .start
  | .bar, .ident | .namedBar, .ident | .localName, .ident
  | .bar, .star | .namedBar, .star | .localName, .star => .compound
  | .dot, .ident => .compound
  | .colon, .colon => .doubleColon
  | .colon, .ident | .doubleColon, .ident | .colon, .function | .doubleColon, .function => .compound
  | _, _ => .invalid

def selectorStep (src : Source) (p : Position) (t : Token) : Position := p.shift (atom src t)

def selectorComplete (p : Position) : Bool :=
  match p with
  | .typeName | .universal | .compound | .gap => true
  | _ => false

theorem shift_comment (src : Source) (p : Position) (i j : Nat) :
    selectorStep src p ⟨.comment, i, j⟩ = p := by cases p <;> rfl

example : Position.typeName.shift .bar = .namedBar := by decide
example : Position.namedBar.shift .bar = .start := by decide
example : Position.gap.shift .ident = .typeName := by decide
example : Position.typeName.shift .ident = .invalid := by decide
example : Position.relative.shift .combinator = .start := by decide
example : Position.start.shift .combinator = .invalid := by decide
example : Position.dot.shift .space = .invalid := by decide
example : Position.doubleColon.shift .function = .compound := by decide

end Spec.CSS.Selector
