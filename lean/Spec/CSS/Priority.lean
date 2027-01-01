import Spec.CSS.Spelling
import Spec.CSS.Stream

namespace Spec.CSS

def trivia (k : Kind) : Bool := k == .whitespace || k == .comment || k == .bom

def skipTrivia (ts : List Token) (i : Nat) : Nat :=
  i + ((ts.drop i).takeWhile (fun t => trivia t.kind)).length

def itemEnd (ts : List Token) (i : Nat) : Bool :=
  match ts[i]? with
  | none => true
  | some t => t.kind == .semicolon || t.kind == .closeBrace || t.kind == .eof

def bang (src : Source) (t : Token) : Bool :=
  t.kind == .delim && (peek src t.start).value == 33

def priorityWord (src : Source) (t : Token) : Bool :=
  t.kind == .ident && nameMatches src t.start t.stop [105, 109, 112, 111, 114, 116, 97, 110, 116]

def important (src : Source) (ts : List Token) (i : Nat) : Bool :=
  match ts[i]? with
  | none => false
  | some t =>
    let j := skipTrivia ts (i + 1)
    match ts[j]? with
    | none => false
    | some word => bang src t && priorityWord src word && itemEnd ts (skipTrivia ts (j + 1))

example : important [33, 32, 73, 109, 112, 111, 114, 116, 97, 110, 116]
    [⟨.delim, 0, 1⟩, ⟨.whitespace, 1, 2⟩, ⟨.ident, 2, 11⟩, eof 11] 0 := by decide +kernel

end Spec.CSS
