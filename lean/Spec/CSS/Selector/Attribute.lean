import Spec.CSS.Spelling
import Spec.CSS.Stream

namespace Spec.CSS.Selector

inductive Attribute where
  | start | wildcard | localName | bare | bar | after | equals | value | modifier | done | invalid
  deriving DecidableEq, Repr

inductive AttrSymbol where
  | skip | space | ident | flag | string | star | bar | equal | matcher | other
  deriving DecidableEq, Repr

def attrDelim (c : Nat) : AttrSymbol :=
  if c = 42 then .star
  else if c = 124 then .bar
  else if c = 61 then .equal
  else if c = 36 ∨ c = 94 ∨ c = 126 then .matcher
  else .other

def attrSymbol (src : Source) (t : Token) : AttrSymbol :=
  match t.kind with
  | .comment | .bom => .skip
  | .whitespace => .space
  | .ident =>
    if nameMatches src t.start t.stop [105] || nameMatches src t.start t.stop [115] then .flag
    else .ident
  | .string => .string
  | .delim => attrDelim (peek src t.start).value
  | _ => .other

def Attribute.shift : Attribute → AttrSymbol → Attribute
  | a, .skip => a
  | .start, .star => .wildcard
  | .start, .bar | .wildcard, .bar => .localName
  | .start, .ident | .start, .flag => .bare
  | .bare, .bar => .bar
  | .localName, .ident | .localName, .flag | .bar, .ident | .bar, .flag => .after
  | .bare, .space => .after
  | .bare, .star | .bare, .matcher | .after, .bar | .after, .star | .after, .matcher => .equals
  | .bare, .equal | .after, .equal | .equals, .equal | .bar, .equal => .value
  | .value, .ident | .value, .flag | .value, .string => .modifier
  | .modifier, .flag => .done
  | .start, .space => .start
  | .after, .space => .after
  | .value, .space => .value
  | .modifier, .space => .modifier
  | .done, .space => .done
  | _, _ => .invalid

def attributeStep (src : Source) (a : Attribute) (t : Token) : Attribute :=
  a.shift (attrSymbol src t)

def attributeComplete (a : Attribute) : Bool :=
  match a with
  | .bare | .after | .modifier | .done => true
  | _ => false

example : Attribute.bare.shift .bar = .bar := by decide
example : Attribute.bar.shift .equal = .value := by decide
example : Attribute.bar.shift .ident = .after := by decide
example : Attribute.bar.shift .space = .invalid := by decide
example : Attribute.after.shift .bar = .equals := by decide
example : Attribute.modifier.shift .ident = .invalid := by decide
example : attrSymbol [92, 54, 57, 32] ⟨.ident, 0, 4⟩ = .flag := by decide +kernel

end Spec.CSS.Selector
