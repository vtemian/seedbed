import Spec.CSS.Build
import Spec.CSS.Classify

namespace Spec.CSS

inductive Action where
  | shift | close | closeBlock | endAtRule | separator | value | priority | start
  deriving DecidableEq, Repr

def componentClose : Branch → Option Kind
  | .functionValue | .parens => some .closeParen
  | .brackets => some .closeBracket
  | .curly => some .closeBrace
  | _ => none

def nestedBody (top parent : Branch) : Bool :=
  top == .block || top == .declaration || top == .value || top == .important || parent == .block

def action (top parent : Branch) (k : Kind) : Action :=
  match componentClose top with
  | some close => if k == close then .close else .shift
  | none =>
    let nested := nestedBody top parent
    if k == .closeBrace && nested then .closeBlock
    else if k == .semicolon && top == .atRule then .endAtRule
    else if k == .semicolon && nested then .separator
    else if k == .colon && top == .declaration then .value
    else if k == .delim && top == .value then .priority
    else if (top == .stylesheet || top == .block) && !trivia k &&
        (nested || (k != .cdo && k != .cdc)) then .start
    else .shift

def openGroup (top : Branch) : Kind → Option Branch
  | .function => some .functionValue
  | .openParen => some .parens
  | .openBracket => some .brackets
  | .openBrace =>
    if top == .atRule || top == .qualifiedRule || top == .invalid then some .block else some .curly
  | _ => none

namespace Build

def finishItem (s : Build) (stop : Nat) : Build :=
  match s.atDepth 0 with
  | .block | .stylesheet => s
  | .value | .important => (s.endMark stop false).endMark stop false
  | _ => s.endMark stop false

def shift (s : Build) (t : Token) : Build :=
  match openGroup (s.atDepth 0) t.kind with
  | none => s.leaf t
  | some k => (s.beginMark k t.start).leaf t

def perform (s : Build) (src : Source) (ts : List Token) (ends : List Nat)
    (i : Nat) (t : Token) : Action → Build
  | .shift => s.shift t
  | .close => (s.leaf t).endMark t.stop false
  | .closeBlock =>
    let done := (s.finishItem t.start).leaf t
    (done.endMark t.stop false).endMark t.stop true
  | .endAtRule => (s.leaf t).endMark t.stop false
  | .separator => (s.finishItem t.start).leaf t
  | .value => (s.leaf t).beginMark .value t.stop
  | .priority =>
    if important src ts i then ((s.endMark t.start false).beginMark .important t.start).leaf t
    else s.leaf t
  | .start =>
    let k := classify src ts ends i (s.atDepth 0 == .block)
    (s.beginMark k t.start).shift t

def act (s : Build) (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) (t : Token) : Build :=
  s.perform src ts ends i t (action (s.atDepth 0) (s.atDepth 1) t.kind)

example : action .brackets .functionValue .closeParen = .shift := by decide
example : action .functionValue .value .semicolon = .shift := by decide
example : action .block .qualifiedRule .cdc = .start := by decide
example : action .stylesheet .stylesheet .cdc = .shift := by decide
example : action .atRule .block .semicolon = .endAtRule := by decide
example : action .important .declaration .closeBrace = .closeBlock := by decide
example : openGroup .qualifiedRule .openBrace = some .block := by decide
example : openGroup .value .openBrace = some .curly := by decide

private def valStart : Build :=
  ((empty.beginMark .declaration 0).leaf ⟨.ident, 0, 1⟩).leaf ⟨.colon, 1, 2⟩

example : ((valStart.beginMark .value 2).act [] [] [] 0 ⟨.semicolon, 2, 3⟩).rows =
    valStart.rows ++ [⟨.branch .value, 2, 2, 2⟩, ⟨.branch .declaration, 0, 2, 0⟩,
      ⟨.leaf .semicolon, 2, 3, 4⟩] := by decide +kernel

end Build
end Spec.CSS
