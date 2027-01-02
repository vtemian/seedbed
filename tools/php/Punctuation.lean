import Spec.PHP.Full.Punctuation

open Spec.PHP.Full

def other : List Nat → Option Nat
  | [35, 91] => none
  | 35 :: _ | [47, 42] | [47, 47] => some 392
  | [63, 62] => some 396
  | [36, b] => if Label.start b then some 266 else none
  | [46, b] => if 48 ≤ b ∧ b ≤ 57 then some 261 else none
  | _ => none

def parses : List Nat → Nat
  | [35, 91] => 0
  | 35 :: _ | [47, 47] | [63, 62] | [123, 125] | [59] => 1
  | [59, b] => if [9, 10, 13, 32, 35, 59].contains b then 1 else 0
  | _ => 0

def next (input : IO.FS.Stream) : IO (Nat × Nat × Nat × Nat × List Nat) := do
  let row ← input.getLine
  let some (start :: kind :: stop :: parse :: src) :=
    (row.trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError s!"Missing or invalid PHP probe {row}")
  return (start, kind, stop, parse, src)

def boundaries : List (String × String × Nat × Nat) :=
  [("(int)", "$x;", 381, 1), ("( \tInT )", "1;", 381, 1),
   ("(", "int2);", 40, 1), ("(", "int\n);", 40, 1),
   ("<<<DOC\n", "text\nDOC;\n", 398, 1), ("<<<'ID'\r\n", "text\r\nID;\r\n", 398, 1),
   ("<<< \t\"ID\"\n", "text\nID;\n", 398, 1), ("<<", "<9\n", 377, 0),
   ("<<", "<DOC", 377, 0), ("<<", "<'ID\"\n", 377, 0)]

def priorities (input : IO.FS.Stream) : IO Unit := do
  for (token, rest, expected, accepted) in boundaries do
    let (start, kind, stop, parse, src) ← next input
    let shorter := if token.startsWith "(" then (40, 7) else (377, 8)
    unless src = Keyword.bytes ("<?php " ++ token ++ rest) ∧ start = 6 ∧ kind = expected ∧
        stop = 6 + token.utf8ByteSize ∧ parse = accepted ∧
        Punctuation.read (src.drop start) start = some shorter do
      throw (IO.userError s!"Wrong priority for {token} in {src} at {start}..{stop}, kind {kind}, parse {parse}")

def contexts (input : IO.FS.Stream) : IO Unit := do
  let file ← IO.FS.readBinFile "../crates/seedbed_php/resources/punctuation.php"
  let source := file.data.toList.map UInt8.toNat
  let mut remaining := [([38], 409), ([38], 410)] ++ Punctuation.entries.erase ([38], 38)
  let mut last := 6
  for _ in [:63] do
    let (start, kind, stop, parse, src) ← next input
    unless src = source ∧ last ≤ start ∧ start < stop ∧ stop ≤ src.length ∧ parse = 1 do
      throw (IO.userError s!"Unexpected punctuation fixture row at {start}")
    let spelling := (src.drop start).take (stop - start)
    unless (spelling, kind) ∈ remaining ∧ Punctuation.read (src.drop start) start = some (kind, stop) do
      throw (IO.userError s!"Unexpected {kind} for {spelling} at {start}..{stop}")
    remaining := remaining.erase (spelling, kind)
    last := stop
  unless remaining.isEmpty do throw (IO.userError s!"Missing punctuation {remaining}")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut matched := 0
  let mut parsed := 0
  let mut excluded := 0
  let starts := (35 :: Punctuation.singles).map (fun b => [b]) ++
    Punctuation.triples.map (fun entry => entry.1.take 2)
  let tails := (List.range 256).map (fun b => [b])
  for stem in starts do
    for tail in (if stem.length = 1 then [] :: tails else tails) do
      let (start, kind, stop, parse, src) ← next input
      let text := stem ++ tail
      unless src = Keyword.bytes "<?php " ++ text ∧ start = 6 ∧ parse = parses text do
        throw (IO.userError s!"Expected {text} with parse flag {parses text}, got {src} at {start} with {parse}")
      match other text with
      | some id =>
        let width := if text = [35, 10] ∨ text = [35, 13] then 1 else text.length
        unless (id, 6 + width) = (kind, stop) do
          throw (IO.userError s!"Unexpected competing token {kind} ending at {stop} for {src}")
        excluded := excluded + 1
      | none =>
        let actual := Punctuation.read text 6
        unless actual = some (kind, stop) do
          throw (IO.userError s!"Lean gave {repr actual} instead of {(kind, stop)} for {src}")
        matched := matched + 1
        parsed := parsed + parse
  priorities input
  contexts input
  unless (← input.getLine).isEmpty do throw (IO.userError "Unexpected extra punctuation probe")
  unless matched = 8793 ∧ parsed = 8 ∧ excluded = 450 do
    throw (IO.userError s!"Unexpected totals {matched} punctuation, {parsed} parsed, {excluded} competing")
  IO.println s!"Matched {matched} raw punctuation probes, {parsed} parsed, {excluded} competitors, {boundaries.length} priority cases and 63 parsed fixture spans."
