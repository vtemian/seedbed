import Spec.PHP.Full.Names
import Spec.PHP.Full.Visibility
import Std.Data.HashSet

open Spec.PHP.Full

def visibility (src : List Nat) (start : Nat) : Option (Nat × Nat) := do
  let name ← Name.read src start
  let id ← match name.shape with
    | .simple => some (Keyword.candidate ((src.drop start).take (name.stop - start)))
    | .qualified => some 265
    | _ => none
  return Visibility.read id name.stop (src.drop name.stop)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut counts := #[0, 0, 0, 0, 0]
  let mut parsed := #[0, 0, 0, 0, 0]
  let mut variants : Std.HashSet (List Nat) := {}
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let some (mode :: start :: token :: stop :: parse :: src) :=
      (row.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Invalid PHP output {row}")
    let rest := src.drop start
    let actual := match mode with
      | 0 | 4 => some (Lookahead.read .amp start rest)
      | 1 => some (Lookahead.read .fromWord start rest)
      | 2 => some (Lookahead.read .enumName start rest)
      | 3 => visibility src start
      | _ => none
    unless actual = some (token, stop) ∧ parse ≤ 1 do
      throw (IO.userError s!"Lean gave {repr actual} for PHP row {row}")
    counts := counts.modify mode (· + 1)
    parsed := parsed.modify mode (· + parse)
    if mode = 4 then
      let suffix := Keyword.bytes "$b;"
      let gap := rest.take (rest.length - suffix.length)
      unless rest = gap ++ suffix ∧ 36 ∉ gap ∧ (Gap.run Gap.initial gap).ready = (token == 409) do
        throw (IO.userError s!"Wrong gap in {row}")
    if mode = 3 && 327 ≤ token && token ≤ 329 && src.drop stop == Keyword.bytes " int $x; }" then
      variants := variants.insert (rest.take (stop - start))
  unless counts = #[806, 789, 3109, 9499, 260116] ∧ parsed = #[17, 532, 572, 5659, 196208] ∧
      variants.size = 5632 do
    throw (IO.userError s!"Incomplete run {repr counts} raw, {repr parsed} parsed, {variants.size} setters")
  IO.println s!"Rust and Lean matched {counts.sum} raw PHP tokens. PHP parse mode preserved {parsed.sum} token arrays."
