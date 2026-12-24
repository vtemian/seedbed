import Proofs.TypeScript.Parser.FullPragmaSpace
import Spec.TypeScript.Full.PragmaRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.lexeme

open Spec.TypeScript file_text

def select : Option Full.PragmaName → Option Name
  | some .reference => some .Reference
  | some .amdModule => some .Module
  | some .amdDependency => some .Dependency
  | none => none

abbrev Key (key : Slice U8) (s : String) : Prop := specSource key = s.toList.map Char.toNat

theorem word_eq {key : Slice U8} {s : String} (xs : Slice Glyph) (h : Key key s) :
    word xs key true = ok (Full.pragmaWord (letters xs) s) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (word_spec xs key true)
  rw [eq, h]
  simp [codes, Full.pragmaWord, adjusted, Function.comp_def]

theorem part_eq {key : Slice U8} {s : String} (xs : Slice Glyph) (h : Key key s) :
    file_text.«prefix» xs key true = ok (Full.pragmaWord ((letters xs).take s.length) s) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (prefix_spec xs key true)
  have he : key.val.length = s.length := by simpa [specSource] using congrArg List.length h
  rw [eq, h, he]
  simp [codes, Full.pragmaWord, adjusted, ← List.map_take, Function.comp_def]

theorem bytes_drop {xs ys : Slice Glyph} {n : Nat} (h : ys.val = xs.val.drop n) :
    letters ys = (letters xs).drop n := by simp [letters, h, List.map_drop]

theorem cons {xs ys : Slice Glyph} {x : Glyph} (h : xs.val = x :: ys.val) :
    letters xs = x.view :: letters ys := by simp [letters, h]

private def readLabel (body : List Full.PragmaChar) : Option Name :=
  let key := body.takeWhile fun c => !Full.pragmaSpace c
  if Full.pragmaEnd (body.drop (key.length + 1)) then
    if Full.pragmaWord key "reference" then some .Reference
    else if Full.pragmaWord key "amd-module" then some .Module
    else if Full.pragmaWord key "amd-dependency" then some .Dependency
    else none
  else none

private theorem from_label (src : Source) (item : Trivia)
    (line : item.kind = .lineComment) :
    select (Full.pragmaName src item) =
      let text := Full.pragmaText src item
      if (text.take 3).map Full.PragmaChar.code == [47, 47, 47] then
        match (text.drop 3).dropWhile Full.pragmaSpace with
        | [] => none
        | left :: body => if left.code == 60 then readLabel body else none
      else none := by
  simp only [Full.pragmaName, line, beq_self_eq_true, guard, ↓reduceIte, Option.pure_def, Option.bind_some]
  split <;> simp [select, readLabel, guard]
  all_goals split_ifs <;> simp_all [select]

theorem directive_spec (src : Source) (item : Trivia) (xs : Slice Glyph)
    (line : item.kind = .lineComment) (same : letters xs = Full.pragmaText src item) :
    lexeme.directive xs ⦃ r => r = select (Full.pragmaName src item) ⦄ := by
  rw [from_label src item line, ← same]
  simp only [lexeme.directive, lift, Std.bind_ok]
  step as ⟨triple, check⟩
  rw [adjusted_false, adjusted_false] at check
  change triple = ((codes xs).take 3 == [47, 47, 47]) at check
  simp only [codes, ← List.map_take] at check
  cases triple with
  | false => simp [← check]
  | true =>
    simp only [← check, ↓reduceIte]
    step as ⟨ys, trim⟩
    step as ⟨zs, _, skipEq⟩
    rw [← bytes_drop trim, ← skipEq]
    step as ⟨entry, he⟩
    cases entry with
    | none => simp [letters, he]
    | some pair =>
      obtain ⟨left, body⟩ := pair
      rw [cons he]
      by_cases accept : left.code = 60#u32
      case neg =>
        have ne : left.view.code ≠ 60 := fun h => accept (UScalar.eq_of_val_eq h)
        simp [accept, ne]
      simp only [accept, ne_eq, not_true_eq_false, Glyph.view, ↓reduceIte, readLabel]
      step as ⟨key, le, eq⟩
      have len : (letters key).length = key.val.length := by simp [letters]
      rw [← eq, len]
      split
      · have over : (letters body).length ≤ key.val.length + 1 := by simp [letters]; scalar_tac
        simp [List.drop_eq_nil_of_le over, Full.pragmaEnd]
      step as ⟨stop, hs⟩
      step as ⟨rest, hr⟩
      step with closed_spec rest as ⟨ends, hend⟩
      rw [bytes_drop hr, hs] at hend
      cases ends <;> simp [← hend]
      rw [word_eq (key := (Array.to_slice (Array.make 9#usize [114#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 110#u8, 99#u8, 101#u8]))) key (s := "reference") rfl, Std.bind_ok]
      split
      · simp
      rw [word_eq (key := (Array.to_slice (Array.make 10#usize [97#u8, 109#u8, 100#u8, 45#u8, 109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8]))) key (s := "amd-module") rfl, Std.bind_ok]
      split
      · simp
      rw [word_eq (key := (Array.to_slice (Array.make 14#usize [97#u8, 109#u8, 100#u8, 45#u8,
        100#u8, 101#u8, 112#u8, 101#u8, 110#u8, 100#u8, 101#u8, 110#u8, 99#u8, 121#u8])))
        key (s := "amd-dependency") rfl, Std.bind_ok]
      split <;> simp

end seedbed_typescript.parser.full.pragma.lexeme
