import Proofs.PHP.Labels
import Proofs.PHP.Visibility
import Proofs.PHP.Whitespace
import Spec.PHP.Full.Casts
open Aeneas Aeneas.Std Result

namespace seedbed_php.cast

open Spec.PHP

def specStatus : CastStatus → Full.Cast.Status
  | .Ordinary => .ordinary
  | .Deprecated => .deprecated
  | .Removed => .removed
  | .Unsupported => .unsupported

def specForm (p : U16 × CastStatus) : Full.Cast.Form := (p.1.val, specStatus p.2)

def specCast (c : Cast) : Full.Cast.Hit := ((c.kind.val, specStatus c.status), c.stop.val)

private def slot (s : Source) : Nat := (s.headD 0 + 5 * s.length) % 32

private theorem slot_lower (s : Source) : slot (s.map Full.Keyword.lower) = slot s := by
  cases s with
  | nil => rfl
  | cons b rest =>
    simp only [slot, List.map_cons, List.length_cons, List.length_map, List.headD_cons]
    unfold Full.Keyword.lower
    split
    · rw [Nat.add_right_comm, Nat.add_mod_right]
    · rfl

private def row (e : Array U8 7#usize × U8 × U16 × CastStatus) : Source × Full.Cast.Form :=
  ((e.1.val.take e.2.1.val).map (·.val), specForm e.2.2)

private theorem widths :
    (FORMS.val.filterMap id).all (fun e => decide (e.2.1.val ≤ 7)) = true := by
  decide +kernel

private def table := FORMS.val.map fun e => e.map row

theorem table_valid :
    (table.filterMap id).all (fun e => decide (e ∈ Full.Cast.entries)) = true ∧
    Full.Cast.entries.all (fun e => decide (table[slot e.1]? = some (some e))) = true := by
  decide +kernel

private theorem selected {s : Source} {e : Option (Source × Full.Cast.Form)}
    (atSlot : table[slot s]? = some e) :
    Full.Cast.lookup s =
      e.bind (fun p => if s.map Full.Keyword.lower = p.1 then some p.2 else none) := by
  cases h : Full.Cast.lookup s with
  | some f =>
    have hit := of_decide_eq_true (List.all_eq_true.mp table_valid.2 _ (Full.Cast.lookup_iff.mp h))
    rw [slot_lower, atSlot] at hit
    cases hit
    simp
  | none =>
    cases e with
    | none => rfl
    | some p =>
      have mem : p ∈ table.filterMap id :=
        List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? atSlot, rfl⟩
      have valid := of_decide_eq_true (List.all_eq_true.mp table_valid.1 _ mem)
      have ne : s.map Full.Keyword.lower ≠ p.1 := by
        intro eq
        have hit : Full.Cast.lookup s = some p.2 := Full.Cast.lookup_iff.mpr (by rw [eq]; exact valid)
        rw [h] at hit
        contradiction
      simp [ne]

private theorem outside {s : Source} (n : s.length < 3 ∨ 7 < s.length) : Full.Cast.lookup s = none := by
  cases h : Full.Cast.lookup s with
  | none => rfl
  | some f =>
    obtain ⟨lo, hi, _⟩ := Full.Cast.letters (Full.Cast.lookup_iff.mp h)
    grind

private theorem open_test (s : Source) (pos : Nat) :
    Full.Cast.read s pos =
      if byteIs s 0 40 then Full.Cast.inside (s.drop 1) (pos + 1) else none := by
  cases s with
  | nil => rfl
  | cons b rest =>
    by_cases h : b = 40 <;> simp [Full.Cast.read, byteIs, readByte, h]

private theorem close_test (src : Source) (pos : Nat) (f : Full.Cast.Form) :
    Full.Cast.finish (src.drop pos) pos f =
      if byteIs (src.drop (blanksEnd src pos)) 0 41 then some (f, blanksEnd src pos + 1) else none := by
  simp [Full.Cast.finish, Full.Cast.gap, blanksEnd, List.drop_drop, byteIs, readByte,
    List.head?_eq_getElem?]

private theorem tail_slice (src : Source) (pos : Nat) :
    (src.drop pos).take (Full.Label.tailEnd src pos - pos) = (src.drop pos).takeWhile Full.Label.part := by
  obtain ⟨suffix, eq⟩ := List.takeWhile_prefix (l := src.drop pos) Full.Label.part
  rw [Full.Label.tailEnd, Nat.add_sub_cancel_left]
  exact (congrArg (fun xs => xs.take ((src.drop pos).takeWhile Full.Label.part).length) eq.symm).trans
    List.take_left

private theorem inside_eq (src : Source) (pos : Nat) :
    let start := blanksEnd src pos
    let stop := Full.Label.tailEnd src start
    Full.Cast.inside (src.drop pos) pos =
      (Full.Cast.lookup ((src.drop start).take (stop - start))).bind (Full.Cast.finish (src.drop stop) stop) := by
  dsimp only
  rw [tail_slice]
  simp only [Full.Cast.inside, Full.Cast.name, Full.Cast.gap, blanksEnd, Full.Label.tailEnd, List.drop_drop]

@[step]
theorem form_spec (text : Slice U8) :
    form text ⦃ r => r.map specForm = Full.Cast.lookup (specSource text) ⦄ := by
  have len : (specSource text).length = text.length := by simp [specSource]
  unfold form
  dsimp only
  split
  case isFalse =>
    rw [outside (s := specSource text) (by scalar_tac)]
    simp
  split
  case isFalse =>
    rw [outside (s := specSource text) (by scalar_tac)]
    simp
  simp only [bind_ok, ite_true, lift]
  step as ⟨byte, hb⟩
  step as ⟨times, ht⟩
  step as ⟨sum, hs⟩
  step as ⟨i, hi⟩
  have head : (specSource text).headD 0 = byte.val := by
    have pos : 0 < (specSource text).length := by scalar_tac
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem pos]
    simp [specSource, hb]
  have index : i.val = slot (specSource text) := by
    rw [slot, head, len]
    simp [hi, hs, ht]
  have lt : i.val < 32 := by rw [index]; exact Nat.mod_lt _ (by decide)
  step as ⟨entry, he⟩
  have cell : FORMS.val[slot (specSource text)]? = some entry := by
    rw [← index, List.getElem?_eq_getElem (by simpa using lt)]
    simp [he]
  have found : table[slot (specSource text)]? = some (entry.map row) := by
    rw [table, List.getElem?_map, cell]
    rfl
  rw [selected found]
  cases entry with
  | none => simp
  | some e =>
    have le := of_decide_eq_true (List.all_eq_true.mp widths e
      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? cell, rfl⟩))
    obtain ⟨bytes, width, kind, status⟩ := e
    dsimp only at le
    simp only [Option.map_some, Option.bind_some, row]
    change (if text.len = core.convert.num.FromUsizeU8.from width then do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bytes.to_slice { start := 0#usize, «end» := text.len }
      let hit ← keyword.starts_word text 0#usize s
      if hit then ok (some (kind, status)) else ok none
      else ok none) ⦃ r => r.map specForm = if (specSource text).map Full.Keyword.lower =
        (bytes.val.take width.val).map (·.val) then some (specForm (kind, status)) else none ⦄
    have cast := core.convert.num.FromUsizeU8.from_val_eq width
    by_cases same : text.len = core.convert.num.FromUsizeU8.from width
    · rw [ite_eq_left same]
      have eq : text.length = width.val := by scalar_tac
      step as ⟨s, h, _⟩
      step as ⟨matchesWord, matchWord⟩
      have word : specSource s = (bytes.val.take width.val).map (·.val) := by
        simp [specSource, h, List.slice, eq]
      have size : (specSource s).length = (specSource text).length := by
        simp [word, len, eq, Nat.min_eq_left le]
      change matchesWord = Full.Lookahead.starts (specSource text) (specSource s) at matchWord
      rw [Full.Lookahead.starts, size, List.take_length, word] at matchWord
      cases matchesWord
      · have diff : (specSource text).map Full.Keyword.lower ≠ (bytes.val.take width.val).map (·.val) :=
          by simpa using matchWord.symm
        simp [-List.map_take, diff]
      · simp [beq_iff_eq.mp matchWord.symm, specForm]
    · rw [ite_eq_right same]
      have ne : (specSource text).map Full.Keyword.lower ≠ (bytes.val.take width.val).map (·.val) := by
        intro heq
        have := congrArg List.length heq
        simp [len, Nat.min_eq_left le] at this
        scalar_tac
      simp [-List.map_take, ne]

@[step]
theorem read_cast_spec (src : Slice U8) (pos : Usize) :
    read_cast src pos ⦃ r => r.map specCast = Full.Cast.read ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold read_cast
  have len : (specSource src).length = src.length := by simp [specSource]
  step as ⟨left, hl⟩
  rw [open_test, ← hl]
  cases left
  · simp
  have room := byteIs_lt hl.symm
  rw [List.length_drop, len] at room
  have hp : pos.val + 1 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨after, ha⟩
  step as ⟨start, hs⟩
  step as ⟨stop, ht⟩
  have bound : start.val ≤ (specSource src).length := by rw [hs]; exact blanksEnd_bound (by scalar_tac)
  have tail := (List.takeWhile_prefix (l := (specSource src).drop start.val) Full.Label.part).length_le
  rw [List.length_drop] at tail
  have range : start.val ≤ stop.val ∧ stop.val ≤ src.length := by
    unfold Full.Label.tailEnd at ht
    scalar_tac
  step as ⟨text, h, _⟩
  step as ⟨o, ho⟩
  have eq : specSource text = ((specSource src).drop start.val).take (stop.val - start.val) := by
    simp only [specSource, h, List.slice, List.map_take, List.map_drop]
  rw [List.drop_drop, ← show after.val = pos.val + 1 by scalar_tac, inside_eq]
  rw [← hs, ← ht, ← eq, ← ho]
  cases o with
  | none => simp
  | some p =>
    obtain ⟨kind, status⟩ := p
    simp only [Option.map_some, Option.bind_some]
    step as ⟨close, hc⟩
    step as ⟨right, hr⟩
    rw [close_test, ← hc, ← hr]
    cases right
    · simp
    have space := byteIs_lt hr.symm
    rw [List.length_drop, len] at space
    have enough : close.val + 1 ≤ src.length := by scalar_tac
    simp only [ite_true]
    step as ⟨last, he⟩
    simp [specCast, specForm, he]

theorem read_cast_progress (src : Slice U8) (pos : Usize) :
    read_cast src pos ⦃ r => ∀ c, r = some c → pos.val + 5 ≤ c.stop.val ∧ c.stop.val ≤ src.length ⦄ := by
  apply WP.spec_mono (read_cast_spec src pos)
  rintro _ h c rfl
  have bounds := Full.Cast.bounds (hit := specCast c) h.symm
  simp only [List.length_drop, specCast, specSource, List.length_map] at bounds
  scalar_tac

end seedbed_php.cast
