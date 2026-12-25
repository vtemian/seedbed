import Proofs.TypeScript.Parser.FullSourceFile
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.memory

open Spec.TypeScript

theorem sufficient_depth_source (src : Slice U8) (kind : full.file.FileKind)
    (h32 : U32.max < Usize.max) {n : Usize} (enough : sufficient_depth (Slice.len src) = ok (some n)) :
    full.source_file.parse_source_file src kind n ⦃ r =>
      r ≠ .Err (.Parse (.Parse .Exhausted)) ⦄ := by
  have room := sufficient_depth_spec src
  rw [enough, WP.spec_ok] at room
  have room := room n rfl
  apply WP.spec_mono (full.source_file.parse_source_file_spec src kind n h32)
  intro r post eq
  subst r
  rcases post.enough (by rw [← room, Nat.two_mul]; exact Nat.le_add_left _ _) with large | ⟨_, _, same, syn, _⟩
  · cases large
  · cases same
    cases syn

end seedbed_typescript.parser.driver.memory
