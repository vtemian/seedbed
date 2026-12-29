import Spec.TypeScript.FileNameRun
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript.JavaScript

inductive SourceType where
  | script | «module»
  deriving DecidableEq, Repr

inductive FileKind where
  | js | mjs | cjs | jsx
  deriving DecidableEq, Repr

namespace FileKind

def classify (path : List Char) : Option FileKind :=
  let base := TypeScript.FileKind.basename path
  if ".js".toList.isSuffixOf base then some .js
  else if ".mjs".toList.isSuffixOf base then some .mjs
  else if ".cjs".toList.isSuffixOf base then some .cjs
  else if ".jsx".toList.isSuffixOf base then some .jsx
  else none

def ofName (name : String) : Option FileKind :=
  classify (TypeScript.FileKind.pathChars name)

def ofBytes (src : Source) : Option FileKind :=
  match validateUtf8 src 0 with
  | some _ => none
  | none => ofName (String.ofList ((Lexical.characters src).map fun x => Char.ofNat x.1))

def sourceType (kind : FileKind) (defaultType : SourceType) : SourceType :=
  match kind with
  | .mjs => .module
  | .cjs => .script
  | .js | .jsx => defaultType

def scannerMode : FileKind → Mode
  | .jsx => .tsx
  | .js | .mjs | .cjs => .ts

theorem module_iff (kind : FileKind) (defaultType : SourceType) :
    kind.sourceType defaultType = .module ↔
      kind = .mjs ∨ (kind = .js ∨ kind = .jsx) ∧ defaultType = .module := by
  cases kind <;> cases defaultType <;> decide

theorem jsx_iff (kind : FileKind) : kind.scannerMode = .tsx ↔ kind = .jsx := by
  cases kind <;> decide

private theorem suffix_end {base ext : List Char} (hit : ext.isSuffixOf base = true)
    (len : 3 ≤ ext.length) : base.reverse.take 3 = ext.reverse.take 3 := by
  obtain ⟨pre, rfl⟩ := List.isSuffixOf_iff_suffix.mp hit
  rw [List.reverse_append, List.take_append_of_le_length (by simpa using len)]

private theorem js_end (path : List Char) (hit : classify path ≠ none) :
    ((TypeScript.FileKind.basename path).reverse.take 3).contains 'j' = true := by
  unfold classify at hit
  dsimp only at hit
  repeat' first
    | contradiction
    | rename_i h; rw [suffix_end h (by decide)]; decide
    | split at hit

private theorem ts_end (path : List Char) (hit : TypeScript.FileKind.classify path ≠ none) :
    ((TypeScript.FileKind.basename path).reverse.take 3).contains 'j' = false := by
  unfold TypeScript.FileKind.classify at hit
  dsimp only at hit
  repeat' first
    | contradiction
    | rename_i h; rw [suffix_end h (by decide)]; decide
    | split at hit

theorem disjoint (name : String) (hit : ofName name ≠ none) :
    TypeScript.FileKind.ofName name = none := by
  rw [TypeScript.FileKind.ofName_eq]
  apply Classical.byContradiction
  intro other
  have h := ts_end _ other
  rw [js_end _ hit] at h
  contradiction

example : ofName "lib/π.js" = some .js := by decide +kernel
example : ofName "dir.ts\\main.mjs" = some .mjs := by decide +kernel
example : ofName ".cjs" = some .cjs := by decide +kernel
example : ofName "dir.d.ts/view.jsx" = some .jsx := by decide +kernel
example : ofName "view.tsx" = none := by decide +kernel
example : ofName "dir.js/" = none := by decide +kernel
example : ofName "app.JS" = none := by decide +kernel
example : ofName "app.js?x" = none := by decide +kernel
example : ofBytes (Lexical.utf8_text "𐐀.jsx") = some .jsx := by decide +kernel
example : ofBytes [255, 46, 106, 115] = none := by decide +kernel
example : ofBytes [46, 106, 115, 192, 128] = none := by decide +kernel

end FileKind

end Spec.TypeScript.JavaScript
