import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript.Full

inductive PragmaName where
  | reference | amdModule | amdDependency
  deriving DecidableEq, Repr

private structure PragmaChar where
  code : Nat
  start : Nat

private def pragmaChars : Nat → List (Nat × Nat) → List PragmaChar
  | _, [] => []
  | pos, (code, width) :: rest => ⟨code, pos⟩ :: pragmaChars (pos + width) rest

private def pragmaText (src : Source) (item : Trivia) : List PragmaChar :=
  pragmaChars item.span.start (Lexical.characters (item.span.bytes src))

private def pragmaSpace (c : PragmaChar) : Bool :=
  c.code != 0x85 && c.code != 0x200B &&
    (whiteSpaceCodes.contains c.code || (lineTerminatorCodes.map Prod.snd).contains c.code)

private def pragmaWord (cs : List PragmaChar) (key : String) : Bool :=
  let lower := fun n => if 65 ≤ n && n ≤ 90 then n + 32 else n
  cs.map (fun c => lower c.code) == key.toList.map (fun c => lower c.toNat)

private def pragmaEnd : List PragmaChar → Bool
  | [] => false
  | c :: rest => (c.code == 47 && rest.head?.any (fun next => next.code == 62)) || pragmaEnd rest

def pragmaName (src : Source) (item : Trivia) : Option PragmaName := do
  guard (item.kind == .lineComment)
  let chars := pragmaText src item
  guard ((chars.take 3).map (·.code) == [47, 47, 47])
  let left :: body := (chars.drop 3).dropWhile pragmaSpace | none
  guard (left.code == 60)
  let name := body.takeWhile fun c => !pragmaSpace c
  guard (pragmaEnd (body.drop (name.length + 1)))
  if pragmaWord name "reference" then some .reference
  else if pragmaWord name "amd-module" then some .amdModule
  else if pragmaWord name "amd-dependency" then some .amdDependency
  else none

private def argumentAt (key : String) (cs : List PragmaChar) : Option Span := do
  guard (pragmaWord (cs.take key.length) key)
  let eq :: after := (cs.drop key.length).dropWhile pragmaSpace | none
  guard (eq.code == 61)
  let quote :: value := after.dropWhile pragmaSpace | none
  guard (quote.code == 34 || quote.code == 39)
  let endQuote ← value.find? (fun c => c.code == quote.code)
  return ⟨quote.start + 1, endQuote.start⟩

private def findArgument (key : String) : List PragmaChar → Option Span
  | [] => none
  | c :: rest =>
    if pragmaSpace c then argumentAt key rest <|> findArgument key rest
    else findArgument key rest

def pragmaArgument (src : Source) (item : Trivia) (key : String) : Option Span := do
  guard (item.kind == .lineComment)
  let span ← findArgument key (pragmaText src item)
  guard (item.span.start < span.start && span.start ≤ span.stop &&
    span.stop < item.span.stop && span.stop < src.length)
  return span

theorem pragmaName_line {src : Source} {item : Trivia} {name : PragmaName}
    (h : pragmaName src item = some name) : item.kind = .lineComment := by
  by_cases hk : item.kind = .lineComment
  · exact hk
  · simp [pragmaName, guard, hk] at h
    contradiction

theorem pragmaArgument_bounds {src : Source} {item : Trivia} {key : String} {span : Span}
    (h : pragmaArgument src item key = some span) :
    item.kind = .lineComment ∧ item.span.start < span.start ∧ span.start ≤ span.stop ∧
      span.stop < item.span.stop ∧ span.stop < src.length := by
  by_cases hk : item.kind = .lineComment
  · simp [pragmaArgument, guard, hk, Option.bind_eq_some_iff] at h
    grind
  · simp [pragmaArgument, guard, hk] at h
    contradiction

end Spec.TypeScript.Full
