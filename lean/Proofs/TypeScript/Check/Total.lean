import Proofs.TypeScript.Check.Checked
import Proofs.TypeScript.Parser.FileResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.checked

open Spec.TypeScript parser.file

def CheckedPost (src : Slice U8) (mode : token.Mode)
    (r : core.result.Result tree.Tree CheckedError) : Prop :=
  CheckedResult (specSource src) (Initial.parseChecked (specSource src) (specMode mode)) r ∨
    (r = .Err (.Parse .TooLarge) ∧ CapacityLimit src mode) ∨
    (r = .Err (.Parse .Exhausted) ∧
      Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val = .fail .exhausted ∧
      MAX_DEPTH.val < Initial.fuel (specSource src))

theorem parse_checked_total (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max) :
    ∃ r, parse_checked src mode = ok r ∧ CheckedPost src mode r := by
  obtain ⟨r, hr, hp⟩ := parse_total src mode h32
  have limits := parse_file_limits src mode h32
  rw [hr, WP.spec_ok] at limits
  by_cases large : r = .Err .TooLarge
  · exact ⟨.Err (.Parse .TooLarge), by simp [parse_checked, hr, large],
      .inr (.inl ⟨rfl, limits.1 large⟩)⟩
  have file : FileResult (specSource src)
      (Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val) r := by
    cases r with
    | Ok => exact hp
    | Err e => cases e <;> first | exact hp | contradiction
  rcases Initial.parse_outcome (specSource src) (specMode mode) MAX_DEPTH.val with exhausted | done
  · have he := file.exhausted_iff.mpr exhausted
    exact ⟨.Err (.Parse .Exhausted), by simp [parse_checked, hr, he],
      .inr (.inr ⟨rfl, limits.2 he⟩)⟩
  rw [done] at file
  have raw : parse src mode ⦃ r =>
      FileResult (specSource src) (Initial.parseFile (specSource src) (specMode mode)) r ⦄ := by
    rw [hr, WP.spec_ok]
    exact file
  obtain ⟨out, ho, hc⟩ := result_of_spec (finish_checked src mode _ raw)
  exact ⟨out, ho, .inl hc⟩

end seedbed_typescript.checked
