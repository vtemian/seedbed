import Proofs.PHP.Echo
import Proofs.PHP.Outside
import Spec.PHP.Inside
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial

open Spec.PHP.Initial

private theorem byte_eq (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

@[step]
theorem paired_spec (src : Slice U8) (pos : Usize) (b : U8) :
    paired src pos b ⦃ r => r = Spec.PHP.Initial.paired b.val ((specSource src).drop pos.val) ⦄ := by
  unfold paired Spec.PHP.Initial.paired
  step as ⟨o, ho⟩
  unfold Spec.PHP.readByte at ho
  rw [List.head?_drop, ← ho]
  cases o with
  | none => simp
  | some c =>
    by_cases h : c.val = b.val <;> simp [byte_eq, h]
    apply Bool.eq_iff_iff.mpr
    simp [h]

@[step]
theorem digit_spec (b : U8) : digit b ⦃ r => r = Spec.PHP.Initial.digit b.val ⦄ := by
  unfold digit
  repeat' split
  all_goals simp [Spec.PHP.Initial.digit]
  all_goals scalar_tac

@[step]
theorem next_inside_spec (src : Slice U8) (pos : Usize) :
    next_inside src pos ⦃ r => r.map (specToken pos.val) =
      nextInside ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold next_inside nextInside
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    rw [List.drop_eq_nil_of_le hp]
    simp [specToken, specKind]
  have hp : pos.val < (specSource src).length := by scalar_tac
  have ne : ((specSource src).drop pos.val).isEmpty = false := by
    rw [List.drop_eq_getElem_cons hp]
    rfl
  rw [ne, ite_eq_right (by decide : ¬ false = true)]
  step as ⟨o, ho⟩
  cases o with
  | some width =>
    have hc : Spec.PHP.closing ((specSource src).drop pos.val) = some width.val := ho.symm
    have hi := (Spec.PHP.closing_progress hc).2
    rw [List.length_drop, len] at hi
    have bound : pos.val + width.val ≤ src.length := by scalar_tac
    step as ⟨stop, hs⟩
    rw [inside.eq_def, hc]
    simp [specToken, specKind, located, hs]
  | none =>
    step as ⟨b, hb⟩
    step as ⟨stop, hs⟩
    have tail : (specSource src).drop pos.val = b.val :: (specSource src).drop stop.val := by
      rw [List.drop_eq_getElem_cons hp]
      simp [specSource, hb, hs]
    have hc : Spec.PHP.closing ((specSource src).drop pos.val) = none := ho.symm
    rw [tail] at hc
    rw [tail, inside_cons hc, ← tail]
    simp only [byte_eq, show (43#u8).val = 43 by rfl, show (42#u8).val = 42 by rfl,
      show (59#u8).val = 59 by rfl]
    split
    · step as ⟨p, hp⟩
      rw [← hp]
      cases p <;> simp [specToken, specKind, located, hs]
    split
    · step as ⟨p, hp⟩
      rw [← hp]
      cases p <;> simp [specToken, specKind, located, hs]
    split
    · simp [specToken, specKind, located, hs]
    step as ⟨s, hw⟩
    rw [← hw]
    cases s
    case true =>
      simp only [ite_true]
      step as ⟨last, hl⟩
      simp [specToken, specKind, located, hl, Spec.PHP.whitespaceEnd]
    simp only [Bool.false_eq_true, ite_false]
    step as ⟨d, hd⟩
    rw [← hd]
    cases d
    case' true =>
      simp only [ite_true, Bool.true_and]
      step as ⟨endWord, he⟩
      rw [← he]
      cases endWord
      case true => simp [specToken, specKind, located, hs]
    all_goals
      simp only [Bool.false_eq_true, ite_false, Bool.false_and]
      step as ⟨echo, he⟩
      rw [← he]
      cases echo
      · simp
      have hl := echoWord_length (Bool.and_eq_true_iff.mp he.symm).1
      rw [List.length_drop, len] at hl
      have room : pos.val + 4 ≤ src.length := by scalar_tac
      simp only [ite_true]
      step as ⟨last, hl⟩
      simp [specToken, specKind, located, hl]

end seedbed_php.initial
