import SeedbedCSS.Funs
import Proofs.CSS.Input
import Proofs.Lexical.Decode
open Aeneas Aeneas.Std Result

namespace seedbed_css

def specSource (src : Slice U8) : Spec.CSS.Source := src.val.map (·.val)

theorem specSource_length (src : Slice U8) : (specSource src).length = src.length := by
  simp [specSource]

def specScalar (s : input.Scalar) : Spec.CSS.Scalar := ⟨s.value.val, s.next.val⟩

namespace input

private theorem byte_at_spec (src : Slice U8) (p : Usize) :
    byte_at src p ⦃ b => b.val = (specSource src).getD p.val 0 ⦄ :=
  seedbed_python.lexer.name.byte_at_getD src p

private theorem decode_eq (src : Slice U8) (p : Usize) :
    decode src p = seedbed_python.lexer.name.decode src p := rfl

private theorem decode_at_spec (src : Slice U8) (p : Usize) (hp : p.val < src.length) :
    decode_at src p ⦃ r => r.map (fun x => (x.1.val, x.2.val)) =
      Spec.Lexical.decode ((specSource src).drop p.val) ⦄ := by
  unfold decode_at
  step with byte_at_spec as ⟨first, hf⟩
  split
  · have h : p.val < (specSource src).length := by rw [specSource_length]; exact hp
    have hb : (specSource src)[p.val] = first.val := by
      simp [hf, List.getD_eq_getElem?_getD, h]
    rw [List.drop_eq_getElem_cons h, hb, Spec.Lexical.decode_ascii _ _ (by scalar_tac)]
    simp [lift, core.convert.num.FromU32U8.from_val_eq]
  · have hb : 128 ≤ (src.val[p.val]!).val := by
      rw [← seedbed_python.lexer.name.specSrc_getD src p.val hp]
      change 128 ≤ (specSource src).getD p.val 0
      rw [← hf]
      scalar_tac
    rw [decode_eq]
    exact seedbed_python.lexer.name.decode_spec_eq src p hp hb

private theorem normalize_spec (x : U32) :
    normalize x ⦃ y => y.val = Spec.CSS.normalize x.val ⦄ := by
  unfold normalize
  split <;> simp only [WP.spec_ok]
  · rfl
  · rfl
  · rfl
  next h0 h12 h13 =>
    have a : x.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    have b : x.val ≠ 12 := fun h => h12 (UScalar.eq_of_val_eq h)
    have c : x.val ≠ 13 := fun h => h13 (UScalar.eq_of_val_eq h)
    simp [Spec.CSS.normalize, a, b, c]

private theorem byte_eq {src : Spec.CSS.Source} {i : Nat} {b : U8}
    (hb : b.val = src.getD i 0) (c : U8) (hc : c.val ≠ 0) :
    b = c ↔ src[i]? = some c.val := by
  rw [show b = c ↔ b.val = c.val from ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩,
    hb, List.getD_eq_getElem?_getD]
  cases src[i]? <;> simp [Ne.symm hc]

@[step]
theorem read_scalar_spec (src : Slice U8) (p : Usize) :
    read_scalar src p ⦃ r => r.map specScalar = Spec.CSS.readScalar (specSource src) p.val ⦄ := by
  unfold read_scalar
  dsimp only
  split
  · simp only [WP.spec_ok, Option.map_none]
    exact (Spec.CSS.readScalar_none.mpr (by rw [specSource_length]; scalar_tac)).symm
  have hp : p.val < src.length := by scalar_tac
  step with byte_at_spec as ⟨b, hb⟩
  have hcr : b = 13#u8 ↔ (specSource src)[p.val]? = some 13 := byte_eq hb _ (by decide)
  simp only [hcr]
  split
  case' isTrue cr =>
    step as ⟨i, hi⟩
    step with byte_at_spec as ⟨c, hc⟩
    rw [hi] at hc
    have hlf : c = 10#u8 ↔ (specSource src)[p.val + 1]? = some 10 := byte_eq hc _ (by decide)
    simp only [hlf]
    split
    · next lf =>
      have h := (List.getElem?_eq_some_iff.mp lf).choose
      rw [specSource_length] at h
      step as ⟨j, hj⟩
      simp only [Spec.CSS.readScalar, specSource_length, hp, ite_eq_left (And.intro cr lf), ↓reduceIte]
      simp [specScalar, hj]
  all_goals
    step with decode_at_spec src p hp as ⟨o, ho⟩
    have hn : ¬ ((specSource src)[p.val]? = some 13 ∧ (specSource src)[p.val + 1]? = some 10) := by
      rintro ⟨_, _⟩
      contradiction
    simp only [Spec.CSS.readScalar, specSource_length, hp, hn, ↓reduceIte, ← ho]
    rcases o with _ | ⟨code, width⟩
    · try step as ⟨n, hn⟩
      simp [specScalar]
      assumption
    · have h := (Spec.Lexical.decode_width _ code.val width.val ho.symm).2.2
      rw [List.length_drop, specSource_length] at h
      step with normalize_spec as ⟨v, hv⟩
      step as ⟨n, he⟩
      simp [specScalar, hv, he]

end input
end seedbed_css
