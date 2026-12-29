import Aeneas
import SeedbedPython.Types
open Aeneas Aeneas.Std

namespace seedbed_python.parser.MemoCode

def spill : Nat := 2147483648

def encode (pos : Nat) : Memo → Nat
  | .Unknown => 0
  | .NoMatch => 1
  | .Matched node e =>
    if pos ≤ 1431655765 ∧ node.val < 2097151 ∧ pos ≤ e.val ∧ e.val - pos < 1024 then
      node.val * 1024 + (e.val - pos) + 2
    else spill

def decode (pos code : Nat) : Memo :=
  if code = 0 then .Unknown
  else if code = 1 then .NoMatch
  else if h : pos ≤ 1431655765 ∧ code ≤ 4294967295 then
    .Matched (U32.ofNat ((code - 2) / 1024) (by scalar_tac))
      (Usize.ofNat (pos + (code - 2) % 1024) (by scalar_tac))
  else .Unknown

theorem decode_matched (pos code : Nat) (node : tree.NodeId) (e : Usize)
    (hp : pos ≤ 1431655765) (lo : 2 ≤ code) (hi : code ≤ 4294967295)
    (hn : node.val = (code - 2) / 1024) (he : e.val = pos + (code - 2) % 1024) :
    decode pos code = .Matched node e := by
  unfold decode
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), dite_eq_left ⟨hp, hi⟩]
  congr 1
  · apply UScalar.eq_of_val_eq
    rw [hn]
    exact UScalar.ofNatCore_val_eq _
  · apply UScalar.eq_of_val_eq
    rw [he]
    exact UScalar.ofNatCore_val_eq _

theorem decode_bounds (pos code : Nat) (node : tree.NodeId) (e : Usize)
    (h : decode pos code = .Matched node e) :
    pos ≤ e.val ∧ e.val < pos + 1024 ∧ e.val < 4294967294 := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases h
    have he : (Usize.ofNat (pos + (code - 2) % 1024) (by scalar_tac)).val =
        pos + (code - 2) % 1024 := UScalar.ofNatCore_val_eq _
    rw [he]
    scalar_tac
  · contradiction

theorem encode_bound (pos : Nat) (entry : Memo) : encode pos entry ≤ spill := by
  cases entry with
  | Unknown | NoMatch => simp [encode, spill]
  | Matched n e =>
    simp only [encode, spill]
    split <;> scalar_tac

theorem decode_encode (pos : Nat) (entry : Memo) (h : encode pos entry < spill) :
    decode pos (encode pos entry) = entry := by
  cases entry with
  | Unknown | NoMatch => rfl
  | Matched node e =>
    simp only [encode] at h ⊢
    split
    · rename_i fits
      apply decode_matched
      all_goals scalar_tac
    · rename_i large
      rw [ite_eq_right large] at h
      exact (Nat.lt_irrefl _ h).elim

theorem encode_cases (pos : Nat) (entry : Memo) :
    encode pos entry = spill ∨
      (encode pos entry < spill ∧ decode pos (encode pos entry) = entry) := by
  rcases Nat.eq_or_lt_of_le (encode_bound pos entry) with h | h
  · exact .inl h
  · exact .inr ⟨h, decode_encode pos entry h⟩

theorem shared (pos : Nat) (a b : Memo) (h : encode pos a < spill)
    (same : encode pos a = encode pos b) : a = b := by
  have hb : encode pos b < spill := same ▸ h
  exact (decode_encode pos a h).symm.trans
    ((congrArg (decode pos) same).trans (decode_encode pos b hb))

theorem encode_boundaries :
    encode 7 (.Matched 0#u32 7#usize) = 2 ∧
    encode 7 (.Matched 2097150#u32 1030#usize) < spill ∧
    encode 7 (.Matched 2097151#u32 7#usize) = spill ∧
    encode 7 (.Matched 0#u32 1031#usize) = spill ∧
    encode 7 (.Matched 0#u32 6#usize) = spill ∧
    encode 7 (.Matched 4294967295#u32 7#usize) = spill ∧
    encode 1431655766 (.Matched 1#u32 1431655766#usize) = spill := by decide

end seedbed_python.parser.MemoCode
