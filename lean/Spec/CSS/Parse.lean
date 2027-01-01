import Spec.CSS.Action
import Spec.CSS.File
import Spec.CSS.Tokenize

namespace Spec.CSS

namespace Build

def walk (src : Source) (ts : List Token) (ends : List Nat) (s : Build) (i : Nat) :
    List Token → Build
  | [] => s
  | t :: rest =>
    if t.kind = .eof then s else walk src ts ends (s.act src ts ends i t) (i + 1) rest

def drain (size : Nat) (block : Bool) (rows : List Row) : List Mark → List Row
  | [] => rows
  | m :: ms => drain size (m.kind == .block) (rows ++ [m.finish size block]) ms

def finish (s : Build) (size : Nat) : List Row := drain size false s.rows s.pending

inductive Closing (size : Nat) : Build → Bool → List Row → Prop where
  | done {rows block} : Closing size ⟨[], rows⟩ block rows
  | pop {m : Mark} {ms rows block body} :
      Closing size ⟨ms, rows ++ [m.finish size block]⟩ (m.kind == .block) body →
      Closing size ⟨m :: ms, rows⟩ block body

inductive Runs (src : Source) (ts : List Token) : Build → Nat → List Token → List Row → Prop where
  | stop {s i body} : Closing src.length s false body → Runs src ts s i [eof src.length] body
  | advance {s : Build} {i} {t : Token} {rest body} : t.kind ≠ .eof →
      Runs src ts (s.act src ts (componentEnds ts) i t) (i + 1) rest body →
      Runs src ts s i (t :: rest) body

end Build

def trailer (size : Nat) (body : List Row) : List Row :=
  body ++ [eofRow size body.length, rootRow size]

def parse (src : Source) : List Row :=
  let ts := tokenize src
  let s := Build.walk src ts (componentEnds ts) .empty 0 ts
  trailer src.length (s.finish src.length)

def Exact (src : Source) (rows : List Row) : Prop :=
  ∃ ts body, Tokenization src ts ∧ Build.Runs src ts .empty 0 ts body ∧
    rows = trailer src.length body

def Tree (src : Source) (v : View) : Prop :=
  ∃ rows, Exact src rows ∧ Means rows 0 rows.length v

example : parse [] = [eofRow 0 0, rootRow 0] := by decide +kernel

example : parse [97, 40] = trailer 2
    [⟨.leaf .function, 0, 2, 0⟩, ⟨.branch .functionValue, 0, 2, 0⟩,
      ⟨.branch .invalid, 0, 2, 0⟩] := by decide +kernel

example : parse [97, 123, 120, 58] = trailer 4
    [⟨.leaf .ident, 0, 1, 0⟩, ⟨.leaf .openBrace, 1, 2, 1⟩,
      ⟨.leaf .ident, 2, 3, 2⟩, ⟨.leaf .colon, 3, 4, 3⟩,
      ⟨.branch .value, 4, 4, 4⟩, ⟨.branch .declaration, 2, 4, 2⟩,
      ⟨.branch .block, 1, 4, 1⟩, ⟨.branch .qualifiedRule, 0, 4, 0⟩] := by decide +kernel

private def asciiBranches (text : String) : List Branch :=
  (parse (text.toList.map Char.toNat)).filterMap fun row =>
    match row.kind with
    | .branch k => some k
    | .leaf _ => none

example : asciiBranches "a{" = [.block, .qualifiedRule, .stylesheet] := by decide +kernel
example : asciiBranches "a{bad" = [.invalid, .block, .qualifiedRule, .stylesheet] := by decide +kernel
example : asciiBranches "a{p:f([)]" =
    [.brackets, .functionValue, .value, .declaration, .block, .qualifiedRule, .stylesheet] :=
  by decide +kernel
example : asciiBranches "a{b:hover{} x:f(!important;[!important]);y:!important !important}" =
    [.block, .qualifiedRule, .brackets, .functionValue, .value, .declaration,
      .value, .important, .declaration, .block, .qualifiedRule, .stylesheet] := by decide +kernel

end Spec.CSS
