import Proofs.Rust.Identifier
import Proofs.Rust.Spelling
import Spec.Rust.Raw
open Aeneas Aeneas.Std Result

namespace Spec.Rust

def RawWord (src : Source) (pos stop : Nat) : Prop :=
  src[pos]? = some 114 ∧ src[pos + 1]? = some 35 ∧ pos + 2 < stop ∧
    IdentifierRun src (pos + 2) true stop

theorem RawWord.boundary {src : Source} {pos stop : Nat} (h : RawWord src pos stop) :
    stop ≤ src.length ∧ identifierStep src stop false = none := by
  have tail {p first finish} (run : IdentifierRun src p first finish) :
      identifierStep src finish first = none ∨ identifierStep src finish false = none := by
    induction run with
    | stop miss => exact .inl miss
    | more _ _ _ ih => exact .inr (ih.elim id id)
  obtain ⟨_, _, lt, run⟩ := h
  refine ⟨run.bounds.2 lt, ?_⟩
  cases run with
  | stop => exact False.elim (Nat.lt_irrefl _ lt)
  | more _ _ rest => exact (tail rest).elim id id

theorem rawIdentifier_result (src : Source) (pos : Nat) :
    match rawIdentifier src pos with
    | .ok none => ¬∃ stop, RawWord src pos stop
    | .ok (some stop) => RawWord src pos stop ∧
        reservedRawName ((src.drop (pos + 2)).take (stop - (pos + 2))) = false
    | .error stop => RawWord src pos stop ∧
        reservedRawName ((src.drop (pos + 2)).take (stop - (pos + 2))) = true := by
  unfold rawIdentifier
  by_cases introBytes : src[pos]? = some 114 ∧ src[pos + 1]? = some 35
  · rw [ite_eq_left introBytes]
    dsimp only [identifierOrKeywordEnd]
    have run := identifierEnd_run src (pos + 2) true
    by_cases he : identifierEnd src (pos + 2) true = pos + 2
    · rw [ite_eq_left he]
      rintro ⟨stop, _, _, lt, other⟩
      have := other.exact_end
      scalar_tac
    · rw [ite_eq_right he]
      have := run.bounds.1
      have word : RawWord src pos (identifierEnd src (pos + 2) true) :=
        ⟨introBytes.1, introBytes.2, by scalar_tac, run⟩
      let stop := identifierEnd src (pos + 2) true
      by_cases h : reservedRawName ((src.drop (pos + 2)).take (stop - (pos + 2))) = true
      · rw [ite_eq_left h]
        exact ⟨word, h⟩
      · rw [ite_eq_right h]
        exact ⟨word, Bool.eq_false_iff.mpr h⟩
  · rw [ite_eq_right introBytes]
    rintro ⟨stop, hr, hh, _⟩
    exact introBytes ⟨hr, hh⟩

end Spec.Rust

namespace seedbed_rust.word

open Spec.Rust

@[local step]
private theorem compare_key (x y : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y ⦃ r =>
      r = (specSource x == specSource y) ⦄ :=
  Slice.Insts.CoreCmpPartialEqSlice_spec x y

@[step]
theorem reserved_raw_name_spec (src : Slice U8) :
    reserved_raw_name src ⦃ r => r = reservedRawName (specSource src) ⦄ := by
  simp only [reserved_raw_name, lift, Std.bind_ok, reservedRawName, List.any_cons,
    List.any_nil, Bool.or_false]
  step as ⟨b, hb⟩
  change b = (specSource src == Spec.Lexical.utf8_text "_") at hb
  rw [← hb]
  cases b
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step as ⟨c, hc⟩
  change c = (specSource src == Spec.Lexical.utf8_text "crate") at hc
  rw [← hc]
  cases c
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step as ⟨v, hv⟩
  change v = (specSource src == Spec.Lexical.utf8_text "self") at hv
  rw [← hv]
  cases v
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step as ⟨t, ht⟩
  change t = (specSource src == Spec.Lexical.utf8_text "Self") at ht
  rw [← ht]
  cases t
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  apply compare_key

def specRaw : core.result.Result (Option Usize) Usize → Except Nat (Option Nat)
  | .Ok item => .ok (item.map (·.val))
  | .Err stop => .error stop.val

private theorem short_prefix {src : Source} {pos : Nat} (h : src.length < pos + 2) :
    rawIdentifier src pos = .ok none := by
  have miss : src[pos + 1]? = none := List.getElem?_eq_none (by scalar_tac)
  simp [rawIdentifier, miss]

private theorem prefix_bytes (src : Source) (pos : Nat) :
    (src.drop pos).take 2 = [114, 35] ↔ src[pos]? = some 114 ∧ src[pos + 1]? = some 35 := by
  have one : src[pos]? = (src.drop pos)[0]? := by simp
  have two : src[pos + 1]? = (src.drop pos)[1]? := by simp
  rw [one, two]
  cases src.drop pos with
  | nil => simp
  | cons _ rest => cases rest <;> simp

@[local step]
private theorem different_key (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      x y ⦃ r => r = false ↔ specSource x = specSource y ⦄ := by
  change core.cmp.PartialEq.ne.default
    (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) x y
    ⦃ r => r = false ↔ specSource x = specSource y ⦄
  unfold core.cmp.PartialEq.ne.default
  step as ⟨b, hb⟩
  simp [hb]

@[step]
theorem raw_identifier_spec (src : Slice U8) (pos : Usize) :
    raw_identifier src pos ⦃ r => specRaw r = rawIdentifier (specSource src) pos.val ⦄ := by
  have hl : (specSource src).length = src.length := by simp [specSource]
  unfold raw_identifier
  dsimp only
  split
  · simp only [WP.spec_ok, specRaw]
    exact (short_prefix (src := specSource src) (pos := pos.val) (by scalar_tac)).symm
  step as ⟨left, hleft⟩
  split
  · simp only [WP.spec_ok, specRaw]
    exact (short_prefix (src := specSource src) (pos := pos.val) (by scalar_tac)).symm
  step as ⟨start, h⟩
  simp only [lift, Std.bind_ok]
  step as ⟨head, hh, _⟩
  step as ⟨diff, hd⟩
  have eq : specSource head = ((specSource src).drop pos.val).take 2 := by
    simp [specSource, hh, List.slice, h, List.map_take, List.map_drop]
  change diff = false ↔ specSource head = [114, 35] at hd
  rw [eq, prefix_bytes] at hd
  unfold rawIdentifier
  simp only [← hd]
  cases diff
  case true => simp [specRaw]
  simp only [Bool.false_eq_true, ↓reduceIte, ← h]
  step as ⟨stop, he⟩
  rw [← he]
  have bounds := (identifierEnd_run (specSource src) start.val true).bounds
  unfold identifierOrKeywordEnd at he
  rw [← he] at bounds
  have hi : stop.val ≤ src.length := by
    by_cases lt : start.val < stop.val
    · have := bounds.2 lt
      scalar_tac
    · scalar_tac
  step as ⟨bytes, hb, _⟩
  split
  · simp [specRaw, *]
  next ne =>
    have hn : stop.val ≠ start.val := fun e => ne (UScalar.eq_of_val_eq e)
    step as ⟨b, hres⟩
    have eq : specSource bytes = ((specSource src).drop start.val).take (stop.val - start.val) := by
      simp only [specSource, hb, List.slice, List.map_take, List.map_drop]
    rw [eq] at hres
    cases b <;> simp [specRaw, hn, ← hres]

end seedbed_rust.word
