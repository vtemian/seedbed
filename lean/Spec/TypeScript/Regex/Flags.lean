import Spec.TypeScript.Regex.Core

namespace Spec.TypeScript.Regex

def flagCodes : List Nat := [100, 103, 105, 109, 115, 117, 118, 121]

def flagFault (inlineFlags : Bool) (seen : List Nat) (code : Nat) : Option Fault :=
  if !flagCodes.contains code then some .unknownFlag
  else if seen.contains code then some .duplicateFlag
  else if inlineFlags && ![105, 109, 115].contains code then some .toggleFlag
  else if (code == 117 && seen.contains 118) || (code == 118 && seen.contains 117) then
    some .conflictingFlags
  else none

private def scanFlags (v : View) (inlineFlags : Bool) (seen : List Nat) (pos : Nat) :
    Read (List Nat) :=
  if _h : pos < v.size then
    let c := v.point pos
    if !identifierPartCode c then ⟨seen, pos, []⟩
    else
      let next := pos + max 1 (v.width pos)
      match flagFault inlineFlags seen c with
      | none => scanFlags v inlineFlags (c :: seen) next
      | some fault =>
        let tail := scanFlags v inlineFlags seen next
        {tail with issues := ⟨fault, pos, next⟩ :: tail.issues}
  else ⟨seen, pos, []⟩
termination_by v.size - pos
decreasing_by
  all_goals exact Nat.sub_lt_sub_left _h (Nat.lt_add_of_pos_right (Nat.le_max_left 1 _))

def readFlags (v : View) : Read Mode :=
  let r := scanFlags v false [] 0
  let mode := if r.value.contains 117 then Mode.unicode
    else if r.value.contains 118 then .sets else .legacy
  ⟨mode, r.next, r.issues⟩

def modifiers (v : View) (pos : Nat) : Read Unit :=
  let set := scanFlags v true [] pos
  if v.code set.next == 45 then
    let clear := scanFlags v true set.value (set.next + 1)
    let empty := if clear.next == pos + 1 then [Issue.mk .emptyModifiers pos clear.next] else []
    let colon := v.expectCode 58 clear.next
    ⟨(), colon.next, set.issues ++ clear.issues ++ empty ++ colon.issues⟩
  else
    let colon := v.expectCode 58 set.next
    ⟨(), colon.next, set.issues ++ colon.issues⟩

private def ascii (s : String) : View := (Context.ascii s).input

example : readFlags (ascii "dgimsuy") = ⟨.unicode, 7, []⟩ := by decide +kernel
example : readFlags (ascii "vuv") =
    ⟨.sets, 3, [⟨.conflictingFlags, 1, 2⟩, ⟨.duplicateFlag, 2, 3⟩]⟩ := by decide +kernel
example : readFlags (view [240, 144, 144, 128] 0 4) =
    ⟨.legacy, 2, [⟨.unknownFlag, 0, 2⟩]⟩ := by decide +kernel
example : modifiers (ascii "mi-s:x") 0 = ⟨(), 5, []⟩ := by decide +kernel
example : modifiers (ascii "g:") 0 = ⟨(), 2, [⟨.toggleFlag, 0, 1⟩]⟩ := by decide +kernel
example : modifiers (ascii "i-i:") 0 = ⟨(), 4, [⟨.duplicateFlag, 2, 3⟩]⟩ := by decide +kernel
example : modifiers (ascii "-:") 0 = ⟨(), 2, [⟨.emptyModifiers, 0, 1⟩]⟩ := by decide +kernel

end Spec.TypeScript.Regex
