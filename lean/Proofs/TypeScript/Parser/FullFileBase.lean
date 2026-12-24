import Proofs.TypeScript.Parser.FullFileWord
import Spec.TypeScript.FileNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_name

open Spec.TypeScript file_text

abbrev Represents (xs : Slice Glyph) (cs : List Char) := codes xs = cs.map Char.toNat

theorem Represents.length {xs : Slice Glyph} {cs : List Char} (h : Represents xs cs) :
    xs.val.length = cs.length := by simpa [codes, letters] using congrArg List.length h

theorem Represents.nonempty {xs ys : Slice Glyph} {cs : List Char} {x : Glyph}
    (h : Represents xs cs) (eq : xs.val = x :: ys.val) :
    ∃ c rest, cs = c :: rest ∧ x.code.val = c.toNat ∧ Represents ys rest := by
  cases cs <;> simp [Represents, codes, letters, Glyph.view, eq] at h
  exact ⟨_, _, rfl, h.1, by simpa [Represents, codes, letters] using h.2⟩

theorem Represents.empty {xs : Slice Glyph} {cs : List Char} (h : Represents xs cs)
    (eq : xs.val = []) : cs = [] :=
  List.eq_nil_of_length_eq_zero (by rw [← h.length, eq]; rfl)

theorem Represents.drop {xs ys : Slice Glyph} {cs : List Char} {n : Nat}
    (h : Represents xs cs) (eq : ys.val = xs.val.drop n) : Represents ys (cs.drop n) := by
  unfold Represents codes letters at *
  simp only [eq, List.map_drop, h]

private theorem boundary_loop_spec (xs : Slice Glyph) (cs : List Char)
    (h : Represents xs cs) (stop : Usize) (le : stop.val ≤ cs.length) :
    boundary_loop xs stop ⦃ k => cs.drop k.val =
      FileKind.basename (cs.take stop.val) ++ cs.drop stop.val ⦄ := by
  have len := h.length
  unfold boundary_loop
  split
  · step as ⟨i, hi⟩
    have advance : stop.val = i.val + 1 := by scalar_tac
    have before : i.val < cs.length := Nat.lt_of_succ_le (by rw [advance] at le; exact le)
    have lim : i.val < xs.val.length := len.symm ▸ before
    step as ⟨c, hc⟩
    have eq : c.code.val = cs[i.val].toNat := by
      have hh := congrArg (fun ys => ys[i.val]?) h
      simpa only [codes, letters, List.getElem?_map, List.getElem?_eq_getElem before,
        List.getElem?_eq_getElem lim, Option.map_some, Option.some.injEq, Glyph.view, ← hc] using hh
    rw [advance, List.take_succ_eq_append_getElem before]
    split
    · have slash : cs[i.val] = '/' := Char.toNat_inj.mp (by
        rw [← eq, ‹c.code = 47#u32›]; rfl)
      simp [FileKind.basename, slash, advance]
    · have ne : cs[i.val] ≠ '/' := by
        intro bad
        apply ‹c.code ≠ 47#u32›
        apply UScalar.eq_of_val_eq
        rw [eq, bad]
        rfl
      apply WP.spec_mono (boundary_loop_spec xs cs h i before.le)
      intro k hk
      rw [hk, List.drop_eq_getElem_cons before]
      simp only [FileKind.basename, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.takeWhile_cons, bne_iff_ne, ite_eq_left ne,
        List.append_assoc]
  · have zero : stop.val = 0 := by scalar_tac
    simp [FileKind.basename, zero]
termination_by stop.val
decreasing_by rw [advance]; exact Nat.lt_succ_self _

theorem basename_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    basename xs ⦃ base => Represents base (FileKind.basename cs) ⦄ := by
  unfold basename boundary
  step with boundary_loop_spec xs cs h (Slice.len xs) (by have := h.length; scalar_tac) as ⟨stop, hs⟩
  apply WP.spec_mono (drop_units_spec xs stop)
  intro base eq
  have hr := h.drop eq
  simpa [hs, h.length] using hr

@[step]
theorem suffix_spec (xs : Slice Glyph) (key : Slice U8) :
    suffix xs key ⦃ b => b = (specSource key).isSuffixOf (codes xs) ⦄ := by
  unfold suffix
  dsimp only
  split
  · rw [WP.spec_ok, Bool.eq_iff_iff, List.isSuffixOf_iff_suffix]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have hl := h.length_le
    simp only [codes, letters, specSource, List.length_map] at hl
    scalar_tac
  step as ⟨start, hs⟩
  step as ⟨base, hb⟩
  apply WP.spec_mono (word_spec base key false)
  intro b hit
  rw [hit, adjusted_false, adjusted_false, Bool.eq_iff_iff, beq_iff_eq,
    List.isSuffixOf_iff_suffix, List.suffix_iff_eq_drop, eq_comm]
  simp [codes, letters, hb, hs, List.map_drop, specSource]

private theorem map_inj : Function.Injective Char.toNat := fun _ _ h => Char.toNat_inj.mp h

theorem code_suffix (cs ys : List Char) :
    (ys.map Char.toNat).isSuffixOf (cs.map Char.toNat) = ys.isSuffixOf cs := by
  rw [Bool.eq_iff_iff, List.isSuffixOf_iff_suffix, List.isSuffixOf_iff_suffix,
    List.suffix_map_iff_of_injective map_inj]

theorem code_take (cs ys : List Char) (n : Nat) :
    ((cs.map Char.toNat).take n == ys.map Char.toNat) = (cs.take n == ys) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← List.map_take]
  exact (List.map_injective_iff.mpr map_inj).eq_iff

end seedbed_typescript.parser.full.file_name
