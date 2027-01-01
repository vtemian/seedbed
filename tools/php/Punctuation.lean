import Spec.PHP.Full.Punctuation

open Spec.PHP.Full

def other : List Nat → Option Nat
  | [35, 91] => none
  | 35 :: _ | [47, 42] | [47, 47] => some 392
  | [63, 62] => some 396
  | [36, b] => if Label.start b then some 266 else none
  | [46, b] => if 48 ≤ b ∧ b ≤ 57 then some 261 else none
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let mut matched := 0
  let mut parsed := 0
  let mut excluded := 0
  let starts := (35 :: Punctuation.singles).map (fun b => [b]) ++
    Punctuation.triples.map (fun entry => entry.1.take 2)
  for stem in starts do
    for tail in [] :: (List.range 256).map (fun b => [b]) do
      let row ← input.getLine
      let some (kind :: stop :: parse :: text) :=
        (row.trimAscii.toString.splitOn " ").mapM String.toNat?
        | throw (IO.userError s!"Missing or invalid PHP probe {row}")
      unless text = stem ++ tail ∧ parse ≤ 1 do
        throw (IO.userError s!"Expected {stem ++ tail}, got {row}")
      match other text with
      | some id =>
        let width := if text = [35, 10] ∨ text = [35, 13] then 1 else text.length
        unless (id, 6 + width) = (kind, stop) do
          throw (IO.userError s!"Unexpected competing token {row}")
        excluded := excluded + 1
      | none =>
        let actual := Punctuation.read text 6
        unless actual = some (kind, stop) do
          throw (IO.userError s!"Lean gave {repr actual} for {row}")
        matched := matched + 1
        parsed := parsed + parse
  unless (← input.getLine).isEmpty do throw (IO.userError "Unexpected extra punctuation probe")
  unless matched = 8802 ∧ parsed = 8 ∧ excluded = 450 do
    throw (IO.userError s!"Unexpected totals {matched} punctuation, {parsed} parsed, {excluded} competing")
  IO.println s!"Matched {matched} raw punctuation tokens. PHP parsed {parsed}. Checked {excluded} competing tokens."
