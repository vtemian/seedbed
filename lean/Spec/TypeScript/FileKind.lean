import Spec.TypeScript.Token

namespace Spec.TypeScript

inductive FileKind where
  | ts | tsx | mts | cts | dts | dmts | dcts
  deriving DecidableEq, Repr

namespace FileKind

def ofMode : Mode → FileKind
  | .ts => .ts
  | .tsx => .tsx

def mode : FileKind → Mode
  | .tsx => .tsx
  | .ts | .mts | .cts | .dts | .dmts | .dcts => .ts

def ambient : FileKind → Bool
  | .dts | .dmts | .dcts => true
  | .ts | .tsx | .mts | .cts => false

def restrictAngles : FileKind → Bool
  | .mts | .cts | .dmts | .dcts => true
  | .ts | .tsx | .dts => false

def reparseAwait (kind : FileKind) (externalModule possibleAwait : Bool) : Bool :=
  externalModule && possibleAwait && !kind.ambient

private def declarationMarker : List Char → Bool
  | '.' :: 'd' :: '.' :: _ => true
  | _ :: rest => declarationMarker rest
  | [] => false

private def urlAuthority : List Char → Bool
  | ':' :: '/' :: '/' :: rest => !rest.contains '/'
  | _ :: rest => urlAuthority rest
  | [] => false

private def rootOnly (path : List Char) : Bool :=
  match path with
  | '/' :: '/' :: rest => !rest.contains '/'
  | '/' :: _ => false
  | drive :: ':' :: '/' :: _ => !drive.isAlpha && urlAuthority path
  | _ => urlAuthority path

def ofName (name : String) : Option FileKind :=
  let path := name.toList.map fun c => if c = '\\' then '/' else c
  let base := (path.reverse.takeWhile (· != '/')).reverse
  if ".d.mts".toList.isSuffixOf base then some .dmts
  else if ".d.cts".toList.isSuffixOf base then some .dcts
  else if ".d.ts".toList.isSuffixOf base then some .dts
  else if ".ts".toList.isSuffixOf base then
    some (if declarationMarker base && !rootOnly path then .dts else .ts)
  else if ".tsx".toList.isSuffixOf base then some .tsx
  else if ".mts".toList.isSuffixOf base then some .mts
  else if ".cts".toList.isSuffixOf base then some .cts
  else none

theorem mode_ofMode (m : Mode) : (ofMode m).mode = m := by cases m <;> rfl

theorem tsx_iff (kind : FileKind) : kind.mode = .tsx ↔ kind = .tsx := by
  cases kind <;> decide

theorem reparseAwait_iff (kind : FileKind) (externalModule possibleAwait : Bool) :
    kind.reparseAwait externalModule possibleAwait = true ↔
      externalModule = true ∧ possibleAwait = true ∧ kind.ambient = false := by
  simp [reparseAwait, and_assoc]

example : ofName "view.tsx" = some .tsx := by decide +kernel
example : ofName "index.d.mts" = some .dmts := by decide +kernel
example : ofName "index.d.cts" = some .dcts := by decide +kernel
example : ofName "style.d.css.ts" = some .dts := by decide +kernel
example : ofName "style.d.css.mts" = some .mts := by decide +kernel
example : ofName "dir.d.css/view.ts" = some .ts := by decide +kernel
example : ofName "dir.d.css\\view.ts" = some .ts := by decide +kernel
example : ofName "x.d.tsx" = some .tsx := by decide +kernel
example : ofName "view.jsx" = none := by decide +kernel
example : ofName "view.TS" = none := by decide +kernel
example : ofName "//host.d.css.ts" = some .ts := by decide +kernel
example : ofName "//host.d.ts" = some .dts := by decide +kernel
example : ofName "file://host.d.css.ts" = some .ts := by decide +kernel
example : ofName "C://host.d.css.ts" = some .dts := by decide +kernel

end FileKind

end Spec.TypeScript
