import Proofs.TypeScript.Parser.FullKeyRead
import Proofs.TypeScript.Parser.FullKeyTake
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

private theorem same_steps {a b : Slice U8} {left right : Key} {xs ys : List Nat}
    (l : left.Reads a xs) (r : right.Reads b ys) (fuel : Nat) (room : xs.length < fuel) :
    same a left b right ⦃ answer => answer = (xs == ys) ⦄ := by
  induction fuel generalizing left right xs ys with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [same, same_loop.eq_def]
    apply WP.spec_bind (take_spec l)
    intro x hx
    apply WP.spec_bind (take_spec r)
    intro y hy
    cases hx with
    | done => cases hy <;> exact (WP.spec_ok _).mpr rfl
    | @more tail u next hl =>
      cases hy with
      | done => exact (WP.spec_ok _).mpr rfl
      | @more rest v other hr =>
        change (if u != v then ok false else same_loop a next b other) ⦃ z => z =
          (u.val :: tail == v.val :: rest) ⦄
        split
        · apply (WP.spec_ok _).mpr
          have ne : u.val ≠ v.val := by scalar_tac
          apply Bool.eq_iff_iff.mpr
          simp [ne]
        · have eq : u.val = v.val := by scalar_tac
          have he : (u.val :: tail == v.val :: rest) = (tail == rest) := by
            apply Bool.eq_iff_iff.mpr
            simp [eq]
          rw [he]
          exact ih hl hr (Nat.lt_of_succ_lt_succ room)

theorem equal_spec {src : Slice U8} {left right : Key} {xs ys : List Nat}
    (l : left.Reads src xs) (r : right.Reads src ys) :
    equal src left right ⦃ answer => answer = (xs == ys) ⦄ :=
  same_steps l r _ (Nat.lt_succ_self _)

private theorem byte_word (word : Slice U8) :
    Key.Reads word ⟨.Scalar, 0#usize, 0#usize, .Raw ⟨0#usize, Slice.len word⟩⟩
      (specSource word) := by
  refine ⟨[], .done, ?_⟩
  simp [Piece.view, specSpan, Span.bytes, specSource]

theorem bytes_spec (text : Slice U8) : bytes text ⦃ key => key.Reads text (specSource text) ⦄ := by
  rw [bytes]
  exact (WP.spec_ok _).mpr (byte_word text)

theorem word_spec {src : Slice U8} {key : Key} {xs : List Nat}
    (h : key.Reads src xs) (expected : Slice U8) :
    word src key expected ⦃ answer => answer = (xs == specSource expected) ⦄ := by
  rw [word]
  apply WP.spec_bind (bytes_spec expected)
  intro k hk
  exact same_steps h hk _ (Nat.lt_succ_self _)

theorem matching_spec {a b : Slice U8} {left right : Key} {xs ys : List Nat}
    (l : left.Reads a xs) (r : right.Reads b ys) :
    matching a left b right ⦃ answer => answer = (xs == ys) ⦄ :=
  same_steps l r _ (Nat.lt_succ_self _)

theorem present_equal_spec {src : Slice U8} {left right : Option Key}
    {xs ys : Option (List Nat)} (l : Valid src left xs) (r : Valid src right ys) :
    present_equal src left right ⦃ answer => answer = xs.any (fun key => ys == some key) ⦄ := by
  cases l with
  | none => exact (WP.spec_ok _).mpr rfl
  | some l =>
    cases r with
    | none => exact (WP.spec_ok _).mpr rfl
    | some r =>
      apply WP.spec_mono (equal_spec l r)
      intro b hb
      rw [hb]
      apply Bool.eq_iff_iff.mpr
      simp
      exact eq_comm

theorem spells_spec (src : Slice U8) (s : text.Span) (how : Spelling) (text : Slice U8) :
    spells src s how text ⦃ b =>
      b = (Full.SourceKey.value (specSource src) (specSpan s) how.view == some (specSource text)) ⦄ := by
  rw [spells]
  apply WP.spec_bind (read_spec src s how)
  intro got h
  generalize Full.SourceKey.value (specSource src) (specSpan s) how.view = answer at h ⊢
  cases h with
  | none => exact (WP.spec_ok _).mpr rfl
  | some rel =>
    apply WP.spec_mono (word_spec rel text)
    intro b hb
    rw [hb]
    apply Bool.eq_iff_iff.mpr
    simp

end seedbed_typescript.parser.full.check_keys
