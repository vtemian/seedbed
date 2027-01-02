import Spec.PHP.Full.Casts

open Spec.PHP Spec.PHP.Full

def code : Cast.Status → Nat
  | .ordinary => 0
  | .deprecated => 1
  | .removed => 2
  | .unsupported => 3

def check (input : IO.FS.Stream) (inner : Source) : IO Nat := do
  let text := 40 :: (inner ++ Keyword.bytes ")$x;")
  let src := Keyword.bytes "<?php " ++ text
  let row ← input.getLine
  let some (actual :: kind :: stop :: error :: warning :: source) :=
    (row.trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError s!"Missing or invalid PHP cast probe {row}")
  let hit := Cast.read text 6
  let (token, endPos, status) := match hit with
    | some ((id, policy), last) => (id, last, code policy)
    | none => (40, 7, 4)
  let observed := hit <|> Cast.read text.tail 7
  let issue := match observed with
    | some ((_, .removed), _) => 2
    | _ => if hit.isSome ∧ endPos + 3 = src.length then 0 else 1
  let deprecated := match observed with
    | some ((id, .deprecated), _) => id
    | _ => 0
  let expected := (status, token, endPos, issue, deprecated)
  unless src = source ∧ expected = (actual, kind, stop, error, warning) do
    throw (IO.userError s!"Expected {expected} for {src}, got {row}")
  return status

def main : IO Unit := do
  let input ← IO.getStdin
  let mut counts := Array.replicate 5 0
  for (word, _) in Cast.entries do
    for mask in [:2 ^ word.length] do
      let text := word.zipIdx.map fun (b, i) => if mask.testBit i then b - 32 else b
      for inner in [text, [32, 9] ++ text ++ [9, 32]] do
        let status ← check input inner
        counts := counts.modify status (· + 1)
    for b in [:256] do
      for inner in [b :: word, word ++ [b]] do
        let status ← check input inner
        counts := counts.modify status (· + 1)
  unless (← input.getLine).isEmpty do throw (IO.userError "Unexpected extra cast probe")
  IO.println s!"PHP cast probes by status (ordinary, deprecated, removed, unsupported, miss) {counts}"
