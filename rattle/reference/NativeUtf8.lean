import NativeAscii
import Proofs.Lexical.StartState

open Aeneas Aeneas.Std Result seedbed_python seedbed_python.lexer
open NativeAscii Proofs.Lexical.Lines Spec.Lexical

namespace NativeUtf8

theorem continuation (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = within 128 191 n) : agrees name.is_continuation n h v := by
  apply WP.spec_mono (name.is_continuation_iff _)
  intro x hx
  rw [same, Bool.eq_iff_iff, hx, toByte_val]
  simp [within]

def low (a : Nat) := cond (Nat.beq a 224) 160 (cond (Nat.beq a 240) 144 128)
def high (a : Nat) := cond (Nat.beq a 237) 159 (cond (Nat.beq a 244) 143 191)

def testsSecond (a b : Nat) (ha : Nat.ble a 255 = true) (hb : Nat.ble b 255 = true)
    (v : Bool) : Prop :=
  name.second_in_range (toByte a ha) (toByte b hb) ⦃ r => r = v ⦄

theorem second (a b : Nat) (ha : Nat.ble a 255 = true) (hb : Nat.ble b 255 = true)
    (v : Bool) (same : v = within (low a) (high a) b) : testsSecond a b ha hb v := by
  apply WP.spec_mono (name.second_in_range_iff _ _)
  intro x hx
  rw [same, Bool.eq_iff_iff, hx, toByte_val, toByte_val]
  unfold low high within
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  by_cases h1 : a = 224 <;> by_cases h2 : a = 240 <;> by_cases h3 : a = 237 <;>
    by_cases h4 : a = 244 <;> simp_all <;> scalar_tac

def readsPayload (n : Nat) (h : Nat.ble n 255 = true) (v : Nat) : Prop :=
  name.payload (toByte n h) ⦃ r => r.val = v ⦄

theorem payloadOf (n : Nat) (h : Nat.ble n 255 = true) (v : Nat)
    (same : v + 128 = n) : readsPayload n h v := by
  apply WP.spec_mono (name.payload_spec _ (by rw [toByte_val]; scalar_tac))
  intro x hx
  rw [toByte_val] at hx
  exact Nat.add_right_cancel (hx.trans same.symm)

def readsBom (source : Slice U8) (v : Bool) : Prop :=
  encoding.has_byte_order_mark source ⦃ r => r = v ⦄

theorem bomAt (source : Slice U8) (v : Bool) (same : v =
    (Nat.beq (readByte (sourceBytes source) 0) 239 &&
     Nat.beq (readByte (sourceBytes source) 1) 187 &&
     Nat.beq (readByte (sourceBytes source) 2) 191)) : readsBom source v := by
  apply WP.spec_mono (has_bom_eq source)
  intro x hx
  rw [hx, same, bom_getD, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, sourceBytes, readByte]
  constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> exact ⟨⟨a.symm,b.symm⟩,c.symm⟩

def tail (s : List Nat) (i : Nat) := s.drop i
def glue (a b : List Nat) := a ++ b

theorem tailZero (s : List Nat) : tail s 0 = s := by simp [tail]
theorem tailNil (i : Nat) : tail [] i = [] := by simp [tail]
theorem tailCons (a : Nat) (s : List Nat) (i : Nat) : tail (a :: s) (i+1) = tail s i := rfl
theorem glueNil (s : List Nat) : glue [] s = s := rfl
theorem glueCons (a : Nat) (s t : List Nat) : glue (a :: s) t = a :: glue s t := rfl

def scalar (c : Nat) := Nat.ble c 55295 || (Nat.ble 57344 c && Nat.ble c 1114111)

theorem scalar_eq (c : Nat) : scalar c = scalar_value c := by
  apply Bool.eq_iff_iff.2
  simp only [scalar, scalar_value, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

theorem payloadPath (n : Nat) : n % 64 = Nat.modCore n 64 := (Nat.modCore_eq_mod n 64).symm

def spelling (c : Nat) : List Nat :=
  cond (Nat.ble (c+1) 128) [c] <|
  cond (Nat.ble (c+1) 2048) [192 + c / 64, 128 + c % 64] <|
  cond (Nat.ble (c+1) 65536) [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]
    [240 + c / 262144, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]

theorem spelling_eq (c : Nat) : spelling c = utf8 c := by
  unfold spelling utf8
  simp only [cond_eq_ite, Nat.ble_eq, Nat.succ_le_iff]

def multi (s : List Nat) (i : Nat) : Option (Nat × Nat) :=
  if 128 ≤ readByte s i then decode (tail s i) else none

theorem multi_iff (s : List Nat) (i c n : Nat) :
    multi s i = some (c,n) ↔
      128 ≤ c ∧ scalar c = true ∧ n = (spelling c).length ∧
        tail s i = glue (spelling c) (tail (tail s i) n) := by
  rw [scalar_eq, spelling_eq]
  unfold multi tail glue readByte
  constructor
  · intro hm
    split at hm
    next large =>
      obtain ⟨hs, ⟨rest, hx⟩, hn⟩ := (decode_eq_some _ _ _).mp hm
      have hb := decode_some_bytes _ _ _ hm
      rw [drop_getD, Nat.add_zero] at hb
      refine ⟨by scalar_tac, hs, hn, ?_⟩
      rw [← hx, hn, List.drop_left]
    next => contradiction
  · rintro ⟨large, hs, hn, eq⟩
    have hm := (decode_eq_some (s.drop i) c n).mpr ⟨hs, ⟨_, eq.symm⟩, hn⟩
    have hb := decode_some_bytes _ _ _ hm
    rw [drop_getD, Nat.add_zero] at hb
    have high : 128 ≤ s.getD i 0 := by
      clear eq hn hs hm
      scalar_tac
    rw [ite_eq_left high, hm]

theorem multiOf (s : List Nat) (i c n : Nat) (large : Nat.ble 128 c = true)
    (hs : scalar c = true) (hn : n = (spelling c).length)
    (eq : tail s i = glue (spelling c) (tail (tail s i) n)) : some (c,n) = multi s i :=
  ((multi_iff s i c n).mpr ⟨Nat.le_of_ble_eq_true large, hs, hn, eq⟩).symm

theorem multiLarge (s : List Nat) (i c n : Nat) (h : multi s i = some (c,n)) :
    Nat.ble 128 c = true := Nat.ble_eq.mpr ((multi_iff s i c n).mp h).1

theorem multiScalar (s : List Nat) (i c n : Nat) (h : multi s i = some (c,n)) :
    scalar c = true := ((multi_iff s i c n).mp h).2.1

theorem multiWidth (s : List Nat) (i c n : Nat) (h : multi s i = some (c,n)) :
    n = (spelling c).length := ((multi_iff s i c n).mp h).2.2.1

theorem multiBytes (s : List Nat) (i c n : Nat) (h : multi s i = some (c,n)) :
    tail s i = glue (spelling c) (tail (tail s i) n) := ((multi_iff s i c n).mp h).2.2.2

def readsCode (source : Slice U8) (pos : Usize) (v : Option (Nat × Nat)) : Prop :=
  name.decode source pos ⦃ r => r.map (fun p => (p.1.val,p.2.val)) = v ⦄

theorem codeAt (source : Slice U8) (pos : Usize) (v : Option (Nat × Nat))
    (same : v = multi (sourceBytes source) pos.val) : readsCode source pos v := by
  unfold readsCode
  rw [same]
  unfold multi sourceBytes
  split
  next h =>
    have hp : pos.val < source.length := name.lt_of_getD source pos.val (by unfold readByte at h; scalar_tac)
    apply name.decode_spec_eq source pos hp
    rw [← name.specSrc_getD source pos.val hp]
    exact h
  next h =>
    unfold name.decode
    step with name.byte_at_getD as ⟨b, hb⟩
    unfold readByte at h
    repeat' split
    all_goals first | scalar_tac | simp



def readsTwo (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat)) : Prop :=
  name.decode_two source pos first ⦃ r => r.map (fun p => (p.1.val,p.2.val)) = v ⦄

theorem codeTwo (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat))
    (hf : first.val = readByte (sourceBytes source) pos.val)
    (lo : Nat.ble 194 first.val = true) (hi : Nat.ble first.val 223 = true)
    (same : v = multi (sourceBytes source) pos.val) : readsTwo source pos first v := by
  have large : 128 ≤ readByte (sourceBytes source) pos.val := by
    rw [← hf]
    have := Nat.le_of_ble_eq_true lo
    scalar_tac
  have hp := name.lt_of_getD source pos.val (Nat.lt_of_lt_of_le (by decide : 0 < 128) large)
  rw [same, multi, ite_eq_left large]
  exact name.decode_two_eq source pos first hp hf (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi)

def readsThree (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat)) : Prop :=
  name.decode_three source pos first ⦃ r => r.map (fun p => (p.1.val,p.2.val)) = v ⦄

theorem codeThree (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat))
    (hf : first.val = readByte (sourceBytes source) pos.val)
    (lo : Nat.ble 224 first.val = true) (hi : Nat.ble first.val 239 = true)
    (same : v = multi (sourceBytes source) pos.val) : readsThree source pos first v := by
  have large : 128 ≤ readByte (sourceBytes source) pos.val := by
    rw [← hf]
    have := Nat.le_of_ble_eq_true lo
    scalar_tac
  have hp := name.lt_of_getD source pos.val (Nat.lt_of_lt_of_le (by decide : 0 < 128) large)
  rw [same, multi, ite_eq_left large]
  exact name.decode_three_eq source pos first hp hf (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi)

def readsFour (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat)) : Prop :=
  name.decode_four source pos first ⦃ r => r.map (fun p => (p.1.val,p.2.val)) = v ⦄

theorem codeFour (source : Slice U8) (pos : Usize) (first : U8) (v : Option (Nat × Nat))
    (hf : first.val = readByte (sourceBytes source) pos.val)
    (lo : Nat.ble 240 first.val = true) (hi : Nat.ble first.val 244 = true)
    (same : v = multi (sourceBytes source) pos.val) : readsFour source pos first v := by
  have large : 128 ≤ readByte (sourceBytes source) pos.val := by
    rw [← hf]
    have := Nat.le_of_ble_eq_true lo
    scalar_tac
  have hp := name.lt_of_getD source pos.val (Nat.lt_of_lt_of_le (by decide : 0 < 128) large)
  rw [same, multi, ite_eq_left large]
  exact name.decode_four_eq source pos first hp hf (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi)

end NativeUtf8
