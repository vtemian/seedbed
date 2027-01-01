import Spec.PHP.Full.Words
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
  for (key, _) in Keyword.entries do
    let misses := [95, 48, 128, 255].map fun b => key ++ [b]
    for text in spellings key ++ misses do
      check 6 (text ++ [59])
      check 7 (text ++ [59])
      check 5 (text ++ bytes "\\Then;")
      check 6 (text ++ bytes "\\Then;")
      check 8 ([92] ++ text ++ [59])
  for text in ["private(set) $x;", "PUBLIC(seT)x;", "yield from $x;", "yield#\nfrom $x\nfrom $y;",
               "enum e {}", "enum extendsX {}", "eChO\\", "if\\Then;", "namespace\\X;",
               "__halt_compiler();", "B\"text\";"] do
    if text != "B\"text\";" then check 5 (bytes text)
    check 8 (bytes text)
    check 9 (bytes text)

def before : Nat → List Nat
  | 0 | 4 => bytes "<?php $a &"
  | 1 => bytes "<?php YiELd"
  | 2 => bytes "<?php eNUm"
  | 3 => bytes "<?php class C { "
  | 5 => bytes "<?php "
  | 6 => bytes "<?php $x->"
  | 7 => bytes "<?php $x?-> /**/ "
  | 8 => bytes "<?php $x?->"
  | _ => bytes "<?php $x-> /**/ -> "

def main : IO Unit := do
  let input ← IO.getStdin
  let counts ← IO.mkRef (Array.replicate 10 0)
  let parsed ← IO.mkRef (Array.replicate 10 0)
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
      | 1 | 2 => Word.read src 6 false
      | _ => Word.read src start (mode >= 6)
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
  unless counts = #[806, 789, 3109, 9499, 260116, 20134, 40248, 20124, 20135, 11] ∧
      parsed = #[17, 532, 572, 5659, 196208, 20130, 20124, 20124, 1, 0] ∧
      variants.size = 5632 do
    throw (IO.userError s!"Incomplete run {repr counts} raw, {repr parsed} parsed, {variants.size} setters")
  IO.println s!"Rust and Lean matched {counts.sum} raw PHP tokens. PHP parse mode preserved {parsed.sum} token arrays."
