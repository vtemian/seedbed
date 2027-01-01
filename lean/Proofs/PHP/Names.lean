import Proofs.PHP.Labels
open Aeneas Aeneas.Std Result

namespace seedbed_php.name

open Spec.PHP

@[step]
theorem link_spec (src : Slice U8) (pos : Usize) :
    link src pos ⦃ r => r.map (·.val) = Full.Name.link (specSource src) pos.val ⦄ := by
  unfold link Full.Name.link
  step as ⟨slash, h⟩
  rw [← h]
  cases slash
  · simp
  have room := byteIs_lt h.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at room
  have hp : pos.val + 1 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨next, hn⟩
  rw [← show next.val = pos.val + 1 by scalar_tac]
  exact label.label_end_spec src next

theorem tail_end_loop_spec (src : Slice U8) (pos : Usize) :
    tail_end_loop pos src ⦃ r => r.val = Full.Name.tailEnd (specSource src) pos.val ⦄ := by
  unfold tail_end_loop
  step as ⟨o, h⟩
  rw [Full.Name.tailEnd, ← h]
  cases o with
  | none => simp
  | some next => exact tail_end_loop_spec src next
termination_by (specSource src).length - pos.val
decreasing_by exact Full.Name.link_decreases h.symm

@[step]
theorem tail_end_spec (src : Slice U8) (pos : Usize) :
    tail_end src pos ⦃ r => r.val = Full.Name.tailEnd (specSource src) pos.val ⦄ :=
  tail_end_loop_spec src pos

private def letters : List U8 :=
  [110#u8, 97#u8, 109#u8, 101#u8, 115#u8, 112#u8, 97#u8, 99#u8, 101#u8]

private def word (src : Slice U8) (pos : Usize) :=
  (((specSource src).drop pos.val).take 9).map (fun b => b ||| 32)

private theorem relative_loop_spec (src : Slice U8) (pos i : Usize) (room : pos.val + 9 ≤ src.length) :
    relative_loop src pos i ⦃ r =>
      r = decide ((word src pos).drop i.val = (letters.map (·.val)).drop i.val) ⦄ := by
  have len : (word src pos).length = 9 := by
    simp [word, specSource, Nat.min_eq_left (show 9 ≤ src.length - pos.val by scalar_tac)]
  have size : (letters.map (·.val)).length = 9 := rfl
  unfold relative_loop
  split
  · have hs : i.val < (word src pos).length := by scalar_tac
    have ht : i.val < (letters.map (·.val)).length := by scalar_tac
    step as ⟨idx, hi⟩
    step as ⟨b, hb⟩
    simp only [lift, bind_ok]
    step as ⟨c, hc⟩
    have left : (word src pos)[i.val] = (b ||| 32#u8).val := by
      simp [word, specSource, hb, hi, UScalar.val_or]
    have right : (letters.map (·.val))[i.val] = c.val := by
      rw [List.getElem_map, hc]
      rfl
    rw [List.drop_eq_getElem_cons hs, List.drop_eq_getElem_cons ht, left, right]
    split
    next ne =>
      have diff : b.val ||| 32 ≠ c.val := by simpa using ne
      simp [diff]
    next same =>
      have eq : b ||| 32#u8 = c := by
        apply UScalar.eq_of_val_eq
        simpa using same
      simp only [eq, List.cons.injEq, true_and]
      step as ⟨next, hn⟩
      rw [← show next.val = i.val + 1 by scalar_tac]
      exact relative_loop_spec src pos next room
  · have ge : 9 ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le (len.le.trans ge), List.drop_eq_nil_of_le (size.le.trans ge)]
termination_by 9 - i.val
decreasing_by scalar_tac

@[step]
theorem relative_spec (src : Slice U8) (pos first : Usize) (lo : pos.val ≤ first.val)
    (hi : first.val ≤ src.length) :
    relative src pos first ⦃ r => r = Full.Name.relative (specSource src) pos.val first.val ⦄ := by
  unfold relative Full.Name.relative
  step as ⟨width, h⟩
  split
  · have ne : first.val ≠ pos.val + 9 := by scalar_tac
    simp [ne]
  · have eq : first.val = pos.val + 9 := by scalar_tac
    simp only [eq, true_and]
    exact relative_loop_spec src pos 0#usize (by scalar_tac)

def specName (n : Name) : Full.Name :=
  ⟨match n.shape with
    | .Simple => .simple
    | .Separator => .separator
    | .Absolute => .absolute
    | .Relative => .relative
    | .Qualified => .qualified, n.stop.val⟩

@[step]
theorem read_name_spec (src : Slice U8) (pos : Usize) :
    read_name src pos ⦃ r => r.map specName = Full.Name.read (specSource src) pos.val ⦄ := by
  unfold read_name Full.Name.read
  have len : (specSource src).length = src.length := by simp [specSource]
  step as ⟨o, h⟩
  rw [← h]
  cases o with
  | none =>
    simp only [Option.map_none]
    step as ⟨slash, hs⟩
    rw [← hs]
    cases slash
    · simp
    have room := byteIs_lt hs.symm
    rw [List.length_drop, len] at room
    have hp : pos.val + 1 ≤ src.length := by scalar_tac
    simp only [ite_true]
    step as ⟨last, he⟩
    rw [← he]
    split
    next eq =>
      step as ⟨next, hn⟩
      simp [specName, eq, hn]
    next ne =>
      have diff : last.val ≠ pos.val := fun e => ne (UScalar.eq_of_val_eq e)
      simp [specName, diff]
  | some first =>
    have bounds := Full.Name.label_bounds (stop := first.val) h.symm
    simp only [Option.map_some]
    step as ⟨last, he⟩
    rw [← he]
    split
    next eq => simp [eq, specName]
    next ne =>
      have diff : last.val ≠ first.val := fun e => ne (UScalar.eq_of_val_eq e)
      step with relative_spec src pos first bounds.1.le (bounds.2.trans len.le) as ⟨rel, hr⟩
      rw [← hr]
      cases rel <;> simp [specName, diff]

theorem read_name_progress (src : Slice U8) (pos : Usize) :
    read_name src pos ⦃ r => ∀ n, r = some n → pos.val < n.stop.val ∧ n.stop.val ≤ src.length ⦄ := by
  apply WP.spec_mono (read_name_spec src pos)
  rintro _ h n rfl
  have bounds := Full.Name.progress (n := specName n) h.symm
  simpa [specSource, specName] using bounds

end seedbed_php.name
