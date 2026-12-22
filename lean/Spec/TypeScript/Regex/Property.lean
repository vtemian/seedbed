import Spec.TypeScript.Regex.Core
import Spec.TypeScript.Regex.PropertyData

namespace Spec.TypeScript.Regex

open PropertyData

private def word (v : View) (start : Nat) : Read String :=
  let stop := v.skip (fun c => c != 36 && Initial.namePart c) start
  ⟨String.ofList ((v.slice start stop).map Char.ofNat), stop, []⟩

private def propertyPair (v : View) (start : Nat) (key : Read String) : Read Bool :=
  let kind := names.lookup key.value
  let value := word v (key.next + 1)
  let keys := if start == key.next then [Issue.mk .nameMissing start start]
    else if kind.isNone then [Issue.mk .nameInvalid start key.next] else []
  let options := if kind == some "General_Category" then categories else scripts
  let values := if value.next == key.next + 1 then [Issue.mk .valueMissing value.next value.next]
    else if kind.isSome && !options.contains value.value then
      [Issue.mk .valueInvalid (key.next + 1) value.next]
    else []
  ⟨false, value.next, keys ++ values⟩

private def singleProperty (mode : Mode) (negated : Bool) (start : Nat) (key : Read String) :
    Read Bool :=
  let reject := fun f => Read.mk false key.next [Issue.mk f start key.next]
  if start == key.next then reject .loneMissing
  else if strings.contains key.value then
    if mode != .sets then reject .stringProperty
    else if negated then reject .stringComplement
    else ⟨true, key.next, []⟩
  else if categories.contains key.value || binary.contains key.value then ⟨false, key.next, []⟩
  else reject .loneInvalid

def classEscape (ctx : Context) (pos : Nat) : Option (Read Bool) := do
  let v := ctx.input
  let letter := v.code (pos + 1)
  if [100, 68, 115, 83, 119, 87].contains letter then return ⟨false, pos + 2, []⟩
  guard (letter == 112 || letter == 80)
  if v.code (pos + 2) != 123 then
    guard ctx.mode.wide
    return ⟨false, pos + 2, [⟨.propertyBraces, pos, pos + 2⟩]⟩
  let key := word v (pos + 3)
  let p := if v.code key.next == 61 then propertyPair v (pos + 3) key
    else singleProperty ctx.mode (letter == 80) (pos + 3) key
  let close := v.expectCode 125 p.next
  let legacy := if ctx.mode.wide then [] else [Issue.mk .propertyMode pos close.next]
  return ⟨p.value, close.next, p.issues ++ close.issues ++ legacy⟩

private def sample (s : String) (m : Mode := .unicode) : Option (Read Bool) :=
  classEscape (.ascii s m) 0

example : sample "\\d" = some ⟨false, 2, []⟩ := by decide +kernel
example : sample "\\p" .legacy = none := by decide +kernel
example : sample "\\p" = some ⟨false, 2, [⟨.propertyBraces, 0, 2⟩]⟩ := by decide +kernel
example : sample "\\p{L}" .legacy =
    some ⟨false, 5, [⟨.propertyMode, 0, 5⟩]⟩ := by decide +kernel
example : sample "\\p{sc=Latn}" = some ⟨false, 11, []⟩ := by decide +kernel
example : sample "\\p{gc=}" =
    some ⟨false, 7, [⟨.valueMissing, 6, 6⟩]⟩ := by decide +kernel
example : sample "\\p{GC=X}" =
    some ⟨false, 8, [⟨.nameInvalid, 3, 5⟩]⟩ := by decide +kernel
example : sample "\\p{RGI_Emoji}" .sets = some ⟨true, 13, []⟩ := by decide +kernel
example : sample "\\P{RGI_Emoji}" .sets =
    some ⟨false, 13, [⟨.stringComplement, 3, 12⟩]⟩ := by decide +kernel

end Spec.TypeScript.Regex
