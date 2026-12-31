import Spec.Rust.Unicode

open Spec.Rust

private def width := 100

private def literal (code : Nat) : String :=
  let hex := (String.ofList (Nat.toDigits 16 code)).toUpper
  if hex.length ≤ 4 then "0x" ++ hex
  else s!"0x{hex.dropEnd 4}_{hex.takeEnd 4}"

private def render (name : String) (ranges : List (Nat × Nat)) : IO String := do
  let count := (ranges.length - 1) / width
  let tail := ranges.drop (count * width)
  let mut lines := #["#[must_use]", s!"pub fn xid_{name.toLower}(code: u32) -> bool " ++ "{"]
  for i in [:count] do
    let some (next, _) := ranges[(i + 1) * width]? | throw (IO.userError "missing page")
    lines := lines.push (s!"    if code < {literal next} " ++ "{")
    lines := lines.push s!"        return super::in_ranges(&{name}[{i}], code);"
    lines := lines.push "    }"
  lines := lines.push s!"    super::in_ranges(&{name}_END, code)"
  lines := lines.push "}" |>.push ""
  lines := lines.push s!"static {name}: [[(u32, u32); {width}]; {count}] = ["
  for i in [:count] do
    lines := lines.push "    ["
    for (lo, hi) in (ranges.drop (i * width)).take width do
      lines := lines.push s!"        ({literal lo}, {literal hi}),"
    lines := lines.push "    ],"
  lines := lines.push "];" |>.push ""
  lines := lines.push s!"static {name}_END: [(u32, u32); {tail.length}] = ["
  for (lo, hi) in tail do
    lines := lines.push s!"    ({literal lo}, {literal hi}),"
  return String.intercalate "\n" (lines.push "];").toList ++ "\n"

def main : IO Unit := do
  let start ← render "START" xidStartRanges
  let part ← render "CONTINUE" xidContinueRanges
  IO.FS.writeFile "../crates/seedbed_rust/src/unicode/tables.rs" (start ++ "\n" ++ part)
