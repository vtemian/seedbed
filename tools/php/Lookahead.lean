import Spec.PHP.Full.Names
import Spec.PHP.Full.Visibility
import Std.Data.HashSet

open Spec.PHP.Full
open Spec.PHP.Full.Keyword (bytes)

def spellings : List Nat → List (List Nat)
  | [] => [[]]
  | b :: bs => (spellings bs).flatMap fun tail =>
    if 97 ≤ b ∧ b ≤ 122 then [b :: tail, (b - 32) :: tail] else [b :: tail]

def gaps := ["#\n", "#\nabc\n", "#\nabc", "#\r\nabc\n", "#\rabc\r", "#\n#[A]\n", "#[A]\n",
  "//?>\n", "//", "/*/", "/***/", "/**/*/", "#\n/*\n*/", "/*\x00*/", "/*a*///b\n#c\r"]

def probes (check : Nat → List Nat → IO Unit) : IO Unit := do
  for b in [:256] do
    check 0 ([32, b] ++ bytes "$b;")
    check 0 ([32, b] ++ bytes "...$b;")
    check 0 (bytes " .." ++ [b] ++ bytes "x;")
    check 1 (bytes " FrOm" ++ [b] ++ bytes "$x;")
    check 1 (bytes " /*" ++ [b] ++ bytes "*/from $x;")
    check 1 (bytes " #" ++ [b] ++ bytes "\nfrom 1;")
    check 2 ([32, b] ++ bytes " {}")
    check 2 (bytes " exten" ++ [b] ++ bytes "sX {}")
    check 2 (bytes " implemen" ++ [b] ++ bytes "sY {}")
  for key in ["extends", "implements"] do
    for text in spellings (bytes key) do
      check 2 ([32] ++ text ++ bytes "X {}")
      check 2 (bytes "#\nA\n" ++ text ++ bytes " {}")
  for gap in gaps ++ ["#\nfrom 1\n", "#\nextendsx\n", "#\n/*\nfrom\n*/"] do
    check 0 (bytes (gap ++ "$b;"))
    check 0 (bytes (gap ++ "...$b;"))
    check 1 (bytes (gap ++ "from $x;"))
    check 2 (bytes (gap ++ "C {}"))
    check 2 (bytes (gap ++ "implementsQ {}"))
  check 0 (bytes "$b;")
  check 0 (bytes "...$b;")
  check 1 (bytes " from")
  check 1 (bytes " from\\Name;")
  check 1 (bytes " fromx;")
  check 2 (bytes ";")
  for gap in "" :: gaps do
    check 4 (bytes (" " ++ gap ++ "$b;"))
  for a in [:256] do
    if a = 36 then continue
    for b in [:256] do
      if b = 36 then continue
      for gap in [[a, b], [35, a, b, 10], [47, 47, a, b, 10], [47, 42, a, b, 42, 47]] do
        check 4 ([32] ++ gap ++ bytes "$b;")
  for key in ["private", "protected", "public"] do
    for text in spellings (bytes (key ++ "(set)")) do
      check 3 text
    for i in [:5] do
      for b in [:256] do
        check 3 (bytes key ++ (bytes "(set)").set i b)
    for suffix in ["", "(set", " (set)", "( set)", "(set )", "/**/(set)", "(set)x", "(set)\\X", "\x08set\t"] do
      check 3 (bytes (key ++ suffix))

def before : Nat → List Nat
  | 0 | 4 => bytes "<?php $a &"
  | 1 => bytes "<?php YiELd"
  | 2 => bytes "<?php eNUm"
  | _ => bytes "<?php class C { "

def visibility (src : List Nat) (start : Nat) : Option (Nat × Nat) := do
  let name ← Name.read src start
  let id ← match name.shape with
    | .simple => some (Keyword.candidate ((src.drop start).take (name.stop - start)))
    | .qualified => some 265
    | _ => none
  return Visibility.read id name.stop (src.drop name.stop)

def main : IO Unit := do
  let input ← IO.getStdin
  let counts ← IO.mkRef #[0, 0, 0, 0, 0]
  let parsed ← IO.mkRef #[0, 0, 0, 0, 0]
  let variants ← IO.mkRef ({} : Std.HashSet (List Nat))
  probes fun group suffix => do
    let row ← input.getLine
    if row.isEmpty then throw (IO.userError s!"Missing probe {group} {suffix}")
    let some (mode :: start :: token :: stop :: parse :: src) :=
      (row.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Invalid PHP output {row}")
    let head := before group
    let expected := head ++ suffix ++ if group = 3 then bytes " int $x; }" else []
    unless group = mode ∧ head.length = start ∧ expected = src do
      throw (IO.userError s!"Expected probe {group} {expected}, got {row}")
    let rest := src.drop start
    let actual := match mode with
      | 0 | 4 => some (Lookahead.read .amp start rest)
      | 1 => some (Lookahead.read .fromWord start rest)
      | 2 => some (Lookahead.read .enumName start rest)
      | 3 => visibility src start
      | _ => none
    unless actual = some (token, stop) ∧ parse ≤ 1 do
      throw (IO.userError s!"Lean gave {repr actual} for PHP row {row}")
    counts.modify (·.modify mode (· + 1))
    parsed.modify (·.modify mode (· + parse))
    if mode = 4 then
      let suffix := Keyword.bytes "$b;"
      let gap := rest.take (rest.length - suffix.length)
      unless rest = gap ++ suffix ∧ 36 ∉ gap ∧ (Gap.run Gap.initial gap).ready = (token == 409) do
        throw (IO.userError s!"Wrong gap in {row}")
    if mode = 3 && 327 ≤ token && token ≤ 329 && src.drop stop == Keyword.bytes " int $x; }" then
      variants.modify (·.insert (rest.take (stop - start)))
  unless (← input.getLine).isEmpty do throw (IO.userError "Unexpected extra probe")
  let counts ← counts.get
  let parsed ← parsed.get
  let variants ← variants.get
  unless counts = #[806, 789, 3109, 9499, 260116] ∧ parsed = #[17, 532, 572, 5659, 196208] ∧
      variants.size = 5632 do
    throw (IO.userError s!"Incomplete run {repr counts} raw, {repr parsed} parsed, {variants.size} setters")
  IO.println s!"Rust and Lean matched {counts.sum} raw PHP tokens. PHP parse mode preserved {parsed.sum} token arrays."
