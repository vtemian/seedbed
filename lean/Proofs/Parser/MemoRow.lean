import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

deriving instance DecidableEq for Memoized

@[step]
theorem widen_byte (i : U8) :
    lift (core.convert.num.FromUsizeU8.from i) ⦃ r => r.val = i.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromUsizeU8.from_val_eq]

theorem val_byte (x : BitVec 8) : (@UScalar.mk .U8 x).val = x.toNat := rfl

theorem widen_exact (value : U32) : action.widen value ⦃ r => r.val = value.val ⦄ := by
  unfold action.widen
  step*
  simp only [r_post, i9_post, i12_post, i5_post, i8_post, i1_post, i4_post, i3_post, i7_post, i11_post,
    i_post, i2_post, i6_post, i10_post, b_post, BitVec.toLEBytes, Nat.reduceSub, Nat.reduceGT,
    ↓reduceIte, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [val_byte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.reducePow]
  simp only [UScalar.bv_toNat]
  scalar_tac

def decodeSlot (s : MemoSlot) : Memo :=
  if s.«end».val = 4294967295 then .Unknown
  else if s.«end».val = 4294967294 then .NoMatch
  else .Matched s.node (UScalar.cast .Usize s.«end»)

def Storable : Memo → Prop
  | .Matched _ e => e.val < 4294967294
  | .Unknown | .NoMatch => True

def stored : Memo → Memo
  | .Matched node e => if e.val < 4294967294 then .Matched node e else .Unknown
  | .Unknown => .Unknown
  | .NoMatch => .NoMatch

theorem stored_eq {e : Memo} (h : Storable e) : stored e = e := by
  cases e with
  | Matched n e => exact ite_eq_left h
  | Unknown | NoMatch => rfl

theorem decode_empty : decodeSlot EMPTY_SLOT = .Unknown := by
  unfold EMPTY_SLOT
  rfl

theorem decode_memo_spec (s : MemoSlot) : decode_memo s ⦃ r => r = decodeSlot s ⦄ := by
  unfold decode_memo decodeSlot
  split
  · rename_i h
    simp only [WP.spec_ok, h]
    rfl
  · rename_i h
    simp only [WP.spec_ok, h]
    rfl
  · rename_i h1 h2
    step with widen_exact as ⟨i, hi⟩
    rw [ite_eq_right (fun h : s.«end».val = 4294967295 => h1 (UScalar.eq_of_val_eq h)),
        ite_eq_right (fun h : s.«end».val = 4294967294 => h2 (UScalar.eq_of_val_eq h))]
    exact congrArg (Memo.Matched s.node) (UScalar.eq_of_val_eq (by simpa using hi))

theorem no_match_end : NO_MATCH = ok 4294967294#u32 := by
  unfold NO_MATCH
  rfl

theorem encode_memo_spec (e : Memo) : encode_memo e ⦃ s => decodeSlot s = stored e ⦄ := by
  unfold encode_memo
  cases e with
  | Unknown => simp only [WP.spec_ok, stored, decode_empty]
  | NoMatch =>
    simp only [no_match_end, bind_ok, WP.spec_ok]
    rfl
  | Matched node e =>
    step as ⟨r, hr, hbig⟩
    by_cases h : e.val ≤ U32.max
    · obtain ⟨x, rfl, hx⟩ := hr h
      simp only [no_match_end, bind_ok, stored]
      split
      · simp only [WP.spec_ok, decodeSlot]
        rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]
        exact congrArg (Memo.Matched node) (UScalar.eq_of_val_eq (by simpa using hx))
      · simp only [WP.spec_ok, decode_empty, ite_eq_right (by scalar_tac : ¬ e.val < 4294967294)]
    · rw [hbig (by scalar_tac)]
      simp only [stored, ite_eq_right (by scalar_tac : ¬ e.val < 4294967294), WP.spec_ok]
      exact decode_empty

theorem memo_index_spec (rule : Memoized) :
    memo_index rule ⦃ i => i.val = rule.ctorIdx ⦄ := by
  cases rule <;> simp [memo_index] <;> rfl

theorem memo_index_lt (row : MemoRow) (rule : Memoized) :
    rule.ctorIdx < row.slots.val.length := by
  rw [Array.length_eq]
  cases rule <;> decide

theorem memo_index_inj (r rule : Memoized) : r.ctorIdx = rule.ctorIdx ↔ r = rule := by
  cases r <;> cases rule <;> decide

def slotAt (row : MemoRow) (rule : Memoized) : MemoSlot :=
  row.slots.val[rule.ctorIdx]'(memo_index_lt row rule)

def memoAt (row : MemoRow) (rule : Memoized) : Memo := decodeSlot (slotAt row rule)

theorem row_get_exact (row : MemoRow) (rule : Memoized) :
    row_get row rule ⦃ e => e = memoAt row rule ⦄ := by
  unfold row_get
  step with memo_index_spec rule as ⟨i, hi⟩
  step with Array.index_usize_spec row.slots i (by rw [hi]; exact memo_index_lt row rule) as ⟨slot, hs⟩
  simp only [hs, hi]
  exact decode_memo_spec _

theorem row_put_stored (row : MemoRow) (rule : Memoized) (e : Memo) :
    row_put row rule e ⦃ row' => ∀ r, memoAt row' r =
      if r = rule then stored e else memoAt row r ⦄ := by
  unfold row_put
  step with encode_memo_spec e as ⟨slot, hs⟩
  step with memo_index_spec rule as ⟨i, hi⟩
  step with Array.update_spec row.slots i slot (by rw [hi]; exact memo_index_lt row rule) as ⟨a, ha⟩
  subst ha
  intro r
  simp only [memoAt, slotAt, Array.set_val_eq, hi, List.getElem_set, memo_index_inj]
  by_cases h : r = rule
  · subst h
    simp [hs]
  · simp [h, Ne.symm h]

@[step]
theorem empty_row_spec : empty_row ⦃ row => ∀ rule, memoAt row rule = .Unknown ⦄ := by
  unfold empty_row
  simp only [WP.spec_ok]
  intro rule
  simp only [memoAt, slotAt, Array.repeat_val, List.getElem_replicate, decode_empty]

end seedbed_python.parser
