import Proofs.CSS.Parser
import Spec.CSS.Checked
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem checked_iff {src : Source} {out : Option (List Row)} :
    Checked src out ↔ some (parse src) = out := by
  have file := (parse_properties src).1
  cases out with
  | none =>
    simp only [Checked, ← parse_exact, reduceCtorEq, iff_false]
    rintro ⟨_, rfl, no⟩
    exact no file
  | some rows =>
    rw [Checked, ← parse_exact, Option.some.injEq]
    exact ⟨And.left, fun eq => ⟨eq, eq ▸ file⟩⟩

theorem checked_unique (src : Source) : ∃! out, Checked src out :=
  ⟨_, checked_iff.mpr rfl, fun _ h => (checked_iff.mp h).symm⟩

end Spec.CSS

namespace seedbed_css.stylesheet

theorem parse_checked_eq (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse_checked src = (do
      let rows ← parser.parse src
      ok (some rows)) := by
  have valid := parser.parse_passes src room
  unfold parse_checked
  cases raw : parser.parse src <;> simp [raw] at valid
  next rows =>
    simp only [Std.bind_ok]
    cases check : file.check (alloc.vec.Vec.deref rows) (Slice.len src) <;> simp [check] at valid
    simp [valid]

@[step]
theorem parse_checked_spec (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse_checked src ⦃ r => ∀ out,
      r.map (fun v => v.val.map specRow) = out ↔ Spec.CSS.Checked (specSource src) out ⦄ := by
  rw [parse_checked_eq src room]
  step with parser.parse_spec src room as ⟨rows, eq⟩
  simp only [Option.map_some, eq, Spec.CSS.checked_iff, implies_true]

theorem parse_checked_lossless (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse_checked src ⦃ r =>
      ∃ rows, r = some rows ∧ Spec.CSS.Exact (specSource src) (rows.val.map specRow) ∧
        Spec.CSS.File (rows.val.map specRow) src.length ∧
        ((rows.val.map specRow).flatMap Spec.CSS.Row.tokens).flatMap
          (Spec.CSS.Token.bytes (specSource src)) = specSource src ⦄ := by
  rw [parse_checked_eq src room]
  step with parser.parse_spec src room as ⟨rows, eq⟩
  refine ⟨rows, rfl, ?_⟩
  rw [eq, ← specSource_length]
  exact ⟨Spec.CSS.parse_exact.mp rfl, (Spec.CSS.parse_properties _).1, Spec.CSS.parse_lossless _⟩

end seedbed_css.stylesheet
