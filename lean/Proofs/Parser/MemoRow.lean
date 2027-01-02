import Proofs.Parser.MemoCode
import Proofs.Parser.MemoLayout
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

private def priorEnd (e : U32) : Usize := Usize.ofNat (e.val - 1) (by scalar_tac)

private theorem priorEnd_val (e : U32) : (priorEnd e).val = e.val - 1 := by
  unfold priorEnd
  exact UScalar.ofNatCore_val_eq _

def decodeSlot (s : MemoSlot) : Memo :=
  if s.«end».val = 0 then .Unknown
  else if s.«end».val = 4294967295 then .NoMatch
  else .Matched s.node (priorEnd s.«end»)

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
    have nz : s.«end».val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq h)
    have nm : s.«end».val ≠ 4294967295 := fun h => h2 (UScalar.eq_of_val_eq h)
    step as ⟨encoded, henc⟩
    step with widen_exact as ⟨i, hi⟩
    rw [ite_eq_right nz, ite_eq_right nm]
    exact congrArg (Memo.Matched s.node) (UScalar.eq_of_val_eq (by
      rw [priorEnd_val, hi]
      scalar_tac))

theorem memo_end_limit : END_LIMIT = ok 4294967294#u32 := by
  unfold END_LIMIT
  rfl

theorem encode_memo_spec (e : Memo) : encode_memo e ⦃ s => decodeSlot s = stored e ⦄ := by
  unfold encode_memo
  cases e with
  | Unknown => simp only [WP.spec_ok, stored, decode_empty]
  | NoMatch =>
    simp only [WP.spec_ok]
    rfl
  | Matched node e =>
    step as ⟨r, hr, hbig⟩
    by_cases h : e.val ≤ U32.max
    · obtain ⟨x, rfl, hx⟩ := hr h
      simp only [memo_end_limit, bind_ok, stored]
      split
      · step as ⟨encoded, henc⟩
        simp only [decodeSlot]
        rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]
        exact congrArg (Memo.Matched node) (UScalar.eq_of_val_eq (by rw [priorEnd_val]; scalar_tac))
      · simp only [WP.spec_ok, decode_empty, ite_eq_right (by scalar_tac : ¬ e.val < 4294967294)]
    · rw [hbig (by scalar_tac)]
      simp only [stored, ite_eq_right (by scalar_tac : ¬ e.val < 4294967294), WP.spec_ok]
      exact decode_empty

theorem memo_index_spec (rule : Memoized) :
    memo_index rule ⦃ i => i.val = rule.ctorIdx ⦄ := by
  cases rule <;> simp [memo_index] <;> rfl

theorem memo_index_lt (rule : Memoized) : rule.ctorIdx < 14 := by
  cases rule <;> decide

theorem memo_index_inj (r rule : Memoized) : r.ctorIdx = rule.ctorIdx ↔ r = rule := by
  cases r <;> cases rule <;> decide

def emptyExtra : ExtraRow := ⟨Array.repeat 14#usize EMPTY_SLOT⟩

def extraAt (extra : List ExtraRow) (n : Nat) : ExtraRow :=
  if n = 0 then emptyExtra else extra[n - 1]?.getD emptyExtra

abbrev LogicalRow := Memoized → Memo

def memoAt (row : LogicalRow) (rule : Memoized) : Memo := row rule

def inlineRow (pos : Nat) (row : MemoRow) : LogicalRow := fun rule =>
  if rule.ctorIdx = 0 then MemoCode.decode pos row.primary.val
  else if rule.ctorIdx = 1 ∧ row.saved.val < 2147483648 then
    MemoCode.decode pos (row.saved.val % 1073741824)
  else if rule.ctorIdx = 3 ∧ 1073741824 ≤ row.saved.val then
    MemoCode.decode pos (row.saved.val % 1073741824)
  else .Unknown

def wideRow (row : ExtraRow) : LogicalRow := fun rule =>
  decodeSlot (row.slots.val[rule.ctorIdx]'(by rw [Array.length_eq]; exact memo_index_lt rule))

theorem wideRow_empty (rule : Memoized) : wideRow emptyExtra rule = .Unknown := by
  simp only [wideRow, emptyExtra, Array.repeat_val, List.getElem_replicate, decode_empty]

def logicalRow (extra : List ExtraRow) (pos : Nat) (row : MemoRow) : LogicalRow :=
  if row.link = 0 then inlineRow pos row else wideRow (extraAt extra row.link)

def MemoTable.val (m : MemoTable) : List LogicalRow :=
  m.rows.val.mapIdx (logicalRow m.extra.val)

theorem memo_length (m : MemoTable) : m.val.length = m.rows.val.length := by
  simp only [MemoTable.val, List.length_mapIdx]

@[step]
theorem empty_row_spec : empty_row ⦃ row => row.primary.val = 0 ∧ row.saved.val = 0 ∧
    ∀ pos rule, memoAt (logicalRow [] pos row) rule = .Unknown ⦄ := by
  unfold empty_row
  simp only [WP.spec_ok]
  refine ⟨rfl, rfl, ?_⟩
  intro pos rule
  cases rule <;> rfl

end seedbed_python.parser
