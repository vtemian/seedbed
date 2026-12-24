import Proofs.TypeScript.Parser.FullKeyStream
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

private inductive NameRead (src : Slice U8) (stop pos : Usize) :
    Bool → Option (List Nat) → Prop
  | none : NameRead src stop pos false none
  | some {xs} :
      Steps src .Scalar stop pos xs →
      Steps src .Identifier stop pos (xs.flatMap utf16) →
      NameRead src stop pos true (some xs)

private theorem name_steps (src : Slice U8) (pos stop : Usize) :
    valid_name src pos stop ⦃ r => NameRead src stop pos r
      (replayName (specSource src) pos.val stop.val) ⦄ := by
  unfold valid_name
  rw [valid_name_loop, replayName]
  split
  next inside =>
    have lt : pos.val < stop.val := by scalar_tac
    rw [dite_eq_left lt]
    obtain ⟨entry, hr, view⟩ := parser.file.result_of_spec
      (scanner.name.replay_unit_spec src pos stop)
    rw [hr, Std.bind_ok, ← view]
    cases entry with
    | none => exact (WP.spec_ok _).mpr .none
    | some u =>
      have hi : u.next.val ≤ stop.val :=
        (replayUnit_some.mp (show replayUnit (specSource src) pos.val stop.val =
          some (scanner.identifier.specUnit u) from view.symm)).2.1
      simp only [Option.map_some, scanner.identifier.specUnit]
      split
      · rw [dite_eq_right (show ¬pos.val < u.next.val by scalar_tac)]
        exact (WP.spec_ok _).mpr .none
      · have lo : pos.val < u.next.val := by scalar_tac
        rw [dite_eq_left lo]
        apply WP.spec_mono (name_steps src u.next stop)
        intro r rest
        generalize replayName (specSource src) u.next.val stop.val = xs at rest ⊢
        cases rest with
        | none => exact .none
        | some scalar decoded =>
          obtain ⟨units, hu, eq⟩ := parser.file.result_of_spec
            (scanner.string.utf16_spec u.value)
          obtain ⟨p, hp, hv⟩ := piece_spec src units
          apply NameRead.some
          · exact .more (chunk := .One u.value)
              (by simp only [refill, hr, Std.bind_ok]) lo hi scalar
          · rw [List.flatMap_cons, ← eq, ← hv]
            exact .more (by simp only [refill, hr, hu, hp, Std.bind_ok]) lo hi decoded
  next =>
    rw [dite_eq_right (show ¬pos.val < stop.val by scalar_tac), WP.spec_ok]
    by_cases h : pos = stop
    · subst pos
      simp only [decide_true, ite_true]
      exact .some .done .done
    · have ne : pos.val ≠ stop.val := by scalar_tac
      rw [ite_eq_right ne]
      simp only [h, decide_false]
      exact .none
termination_by stop.val - pos.val
decreasing_by scalar_decr_tac

theorem scalar_spec (src : Slice U8) (pos stop : Usize) :
    validated src .Scalar pos stop ⦃ r => Valid src r
      (replayName (specSource src) pos.val stop.val) ⦄ := by
  unfold validated
  apply WP.spec_bind (name_steps src pos stop)
  intro r h
  generalize replayName (specSource src) pos.val stop.val = xs at h ⊢
  cases h with
  | none => exact (WP.spec_ok _).mpr .none
  | some h _ =>
    simp only [initial, ↓reduceIte, Std.bind_ok, WP.spec_ok]
    exact Valid.some ⟨_, h, rfl⟩

theorem identifier_spec (src : Slice U8) (pos stop : Usize) :
    validated src .Identifier pos stop ⦃ r => Valid src r
      ((replayName (specSource src) pos.val stop.val).map (·.flatMap utf16)) ⦄ := by
  unfold validated
  apply WP.spec_bind (name_steps src pos stop)
  intro r h
  generalize replayName (specSource src) pos.val stop.val = xs at h ⊢
  cases h with
  | none => exact (WP.spec_ok _).mpr .none
  | some _ h =>
    simp only [initial, ↓reduceIte, Std.bind_ok, WP.spec_ok]
    exact Valid.some ⟨_, h, rfl⟩

end seedbed_typescript.parser.full.check_keys
