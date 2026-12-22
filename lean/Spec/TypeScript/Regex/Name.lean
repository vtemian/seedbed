import Spec.TypeScript.Regex.Hex

namespace Spec.TypeScript.Regex

private def namePart (v : View) (pos : Nat) : Option (Read (List Nat)) := do
  let c := v.point pos
  if identifierPartCode c then return ⟨[c], pos + v.width pos, []⟩
  guard (c == 92 && v.code (pos + 1) == 117)
  let braced := v.code (pos + 2) == 123
  let start := if braced then pos + 3 else pos + 2
  let r := v.hexRun start 0 (if braced then v.size - start else 4)
  guard (braced || r.next == start + 4)
  guard (identifierPartCode r.value)
  if !braced then return ⟨[r.value], r.next, []⟩
  if v.code r.next == 125 then return ⟨[r.value], r.next + 1, []⟩
  let fault := if r.next ≥ v.size then Fault.unexpectedEnd else .escapeBrace
  return ⟨v.slice pos r.next, r.next, [⟨fault, r.next, r.next⟩]⟩

private def nameParts (v : View) (pos : Nat) : Read (List Nat) :=
  if _h : pos < v.size then
    match namePart v pos with
    | none => ⟨[], pos, []⟩
    | some part =>
      let tail := nameParts v (max (pos + 1) part.next)
      ⟨part.value ++ tail.value, tail.next, part.issues ++ tail.issues⟩
  else ⟨[], pos, []⟩
termination_by v.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))

def groupName (v : View) (pos : Nat) : Read (List Nat) :=
  let first := v.point pos
  if identifierStartCode first then
    let tail := nameParts v (pos + v.width pos)
    {tail with value := first :: tail.value}
  else ⟨[], pos, [⟨.groupName, pos, pos⟩]⟩

private def namedHead (v : View) (pos : Nat) : Bool :=
  v.code pos == 40 && v.code (pos + 1) == 63 && v.code (pos + 2) == 60 &&
    v.code (pos + 3) != 61 && v.code (pos + 3) != 33

private def scanNamed (v : View) (pos : Nat) (escaped inClass : Bool) : Bool :=
  if _h : pos < v.size then
    let c := v.code pos
    if escaped then scanNamed v (pos + 1) false inClass
    else if !inClass && c == 47 then false
    else if !inClass && namedHead v pos then true
    else scanNamed v (pos + 1) (c == 92) (c == 91 || (inClass && c != 93))
  else false
termination_by v.size - pos
decreasing_by all_goals exact Nat.sub_lt_sub_left _h (Nat.lt_succ_self _)

def hasNamedCapture (v : View) : Bool := scanNamed v 0 false false

private def sample (s : String) : Read (List Nat) := groupName (Context.ascii s).input 0

private def named (s : String) : Bool := hasNamedCapture (Context.ascii s).input

example : sample ">" = ⟨[], 0, [⟨.groupName, 0, 0⟩]⟩ := by decide +kernel
example : sample "2x>" = ⟨[], 0, [⟨.groupName, 0, 0⟩]⟩ := by decide +kernel
example : sample "\\u0061>" = ⟨[], 0, [⟨.groupName, 0, 0⟩]⟩ := by decide +kernel
example : sample "$_9>" = ⟨[36, 95, 57], 3, []⟩ := by decide +kernel
example : sample "a\\u0062c\\u{64}>" = ⟨[97, 98, 99, 100], 14, []⟩ := by decide +kernel
example : sample "a\\u{10400}>" = ⟨[97, 0x10400], 10, []⟩ := by decide +kernel
example : sample "a\\u002D>" = ⟨[97], 1, []⟩ := by decide +kernel
example : sample "a\\u01>" = ⟨[97], 1, []⟩ := by decide +kernel
example : sample "a\\u{62>" =
    ⟨[97, 92, 117, 123, 54, 50], 6, [⟨.escapeBrace, 6, 6⟩]⟩ := by decide +kernel
example : sample "a\\u{62" =
    ⟨[97, 92, 117, 123, 54, 50], 6, [⟨.unexpectedEnd, 6, 6⟩]⟩ := by decide +kernel
example : groupName (view [60, 240, 144, 144, 128, 62] 0 6) 1 =
    ⟨[0x10400], 3, []⟩ := by decide +kernel
example : named "(?<x>y)" = true := by decide +kernel
example : named "(?<" = true := by decide +kernel
example : named "(?<=x)(?<!y)" = false := by decide +kernel
example : named "\\(?<x>y)" = false := by decide +kernel
example : named "[\\](?<x>)]" = false := by decide +kernel
example : named "[[](?<x>y)" = true := by decide +kernel
example : named "\\\\(?<x>y)" = true := by decide +kernel

end Spec.TypeScript.Regex
