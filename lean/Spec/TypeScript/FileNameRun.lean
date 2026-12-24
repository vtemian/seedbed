import Spec.TypeScript.FileKind

namespace Spec.TypeScript.FileKind

def pathChars (file : String) : List Char :=
  file.toList.map fun c => if c = '\\' then '/' else c

def basename (path : List Char) : List Char :=
  (path.reverse.takeWhile (· != '/')).reverse

def classify (path : List Char) : Option FileKind :=
  let base := basename path
  if ".d.mts".toList.isSuffixOf base then some .dmts
  else if ".d.cts".toList.isSuffixOf base then some .dcts
  else if ".d.ts".toList.isSuffixOf base then some .dts
  else if ".ts".toList.isSuffixOf base then
    some (if declarationMarker base && !rootOnly path then .dts else .ts)
  else if ".tsx".toList.isSuffixOf base then some .tsx
  else if ".mts".toList.isSuffixOf base then some .mts
  else if ".cts".toList.isSuffixOf base then some .cts
  else none

theorem ofName_eq (file : String) : ofName file = classify (pathChars file) := rfl

theorem marker_cons (c : Char) (xs : List Char) :
    declarationMarker (c :: xs) =
      if (c :: xs).take 3 = ['.', 'd', '.'] then true else declarationMarker xs := by
  rw [declarationMarker]
  split
  · simp
  · rename_i h
    split
    · rename_i eq
      cases xs with
      | nil => contradiction
      | cons a rest =>
        cases rest with
        | nil => contradiction
        | cons b tail =>
          simp at eq
          rcases eq with ⟨rfl, rfl, rfl⟩
          exact False.elim (h tail rfl)
    · rfl

theorem authority_cons (c : Char) (xs : List Char) :
    urlAuthority (c :: xs) =
      if (c :: xs).take 3 = [':', '/', '/'] then !((c :: xs).drop 3).contains '/'
      else urlAuthority xs := by
  rw [urlAuthority]
  split
  · simp
  · rename_i h
    split
    · rename_i eq
      cases xs with
      | nil => contradiction
      | cons a rest =>
        cases rest with
        | nil => contradiction
        | cons b tail =>
          simp at eq
          rcases eq with ⟨rfl, rfl, rfl⟩
          exact False.elim (h tail rfl)
    · rfl

theorem root_cons (c : Char) (xs : List Char) :
    rootOnly (c :: xs) =
      if c = '/' then (xs.take 1 == ['/']) && !(xs.drop 1).contains '/'
      else if c.isAlpha && xs.take 2 == [':', '/'] then false else urlAuthority (c :: xs) := by
  by_cases hc : c = '/'
  · subst c
    cases xs with
    | nil => rfl
    | cons a rest =>
      by_cases ha : a = '/'
      · subst a; rfl
      · simp [rootOnly, ha]
  simp only [ite_eq_right hc]
  cases xs with
  | nil => simp [rootOnly, hc]
  | cons a rest =>
    cases rest with
    | nil => simp [rootOnly, hc]
    | cons b tail =>
      by_cases ha : a = ':' <;> by_cases hb : b = '/' <;>
        cases hh : c.isAlpha <;> simp [rootOnly, hc, ha, hb, hh]

end Spec.TypeScript.FileKind
