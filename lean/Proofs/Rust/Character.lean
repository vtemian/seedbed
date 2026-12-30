import Proofs.Rust.Validation
import Spec.Rust.Character
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem readCharacter_eof (src : Source) (pos : Nat) :
    readCharacter src pos = .ok none ↔ pos = src.length := by
  unfold readCharacter
  split
  · simp [*]
  · split
    · simp [*]
    · dsimp only
      split <;> simp [*]

theorem readCharacter_error (src : Source) (pos err : Nat) :
    readCharacter src pos = .error err ↔
      pos ≠ src.length ∧ decodeAt src pos = none ∧ err = pos := by
  unfold readCharacter
  split
  · simp [*]
  · cases h : decodeAt src pos with
    | none => simp [*, eq_comm]
    | some p =>
      obtain ⟨c, width⟩ := p
      simp only
      split <;> simp

theorem readCharacter_progress {src : Source} {pos c next : Nat}
    (h : readCharacter src pos = .ok (some (c, next))) :
    Lexical.scalar_value c = true ∧ pos < next ∧ next ≤ src.length := by
  unfold readCharacter at h
  split at h
  · cases h
  split at h
  · cases h
  next v width hd =>
    obtain ⟨hl, _, hu⟩ := decodeAt_progress hd
    dsimp only at h
    split at h
    next hp =>
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.mp hp.2
      cases h
      exact ⟨by decide, by scalar_tac, hn⟩
    next =>
      cases h
      exact ⟨(decodeAt_some.mp hd).1, by scalar_tac, hu⟩

private theorem raw_lf (src : Source) (pos : Nat) :
    ((Lexical.characters (src.drop pos)).map Prod.fst).head? = some 10 ↔
      src[pos]? = some 10 := by
  constructor
  · intro h
    cases hd : Lexical.decode (src.drop pos) with
    | none => simp [Lexical.characters_of_decode_none _ hd] at h
    | some p =>
      obtain ⟨c, w⟩ := p
      simp [Lexical.characters_of_decode _ _ _ hd] at h
      subst c
      obtain ⟨_, ⟨rest, eq⟩, _⟩ := (Lexical.decode_eq_some _ _ _).mp hd
      rw [← List.head?_drop, ← eq]
      rfl
  · intro h
    obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.drop_eq_getElem_cons hp, he]
    have hd := Lexical.decode_ascii 10 (src.drop (pos + 1)) (by decide)
    rw [Lexical.characters_of_decode _ _ _ hd]
    rfl

private theorem normalize_step (v : Nat) (vs : Source) :
    normalize (v :: vs) =
      if v = 13 ∧ vs.head? = some 10 then 10 :: normalize vs.tail
      else v :: normalize vs := by
  cases vs <;> simp [normalize]

theorem readCharacter_stream {src : Source} {pos c next : Nat}
    (h : readCharacter src pos = .ok (some (c, next))) :
    characters (src.drop pos) = c :: characters (src.drop next) := by
  unfold readCharacter at h
  split at h
  · cases h
  split at h
  · cases h
  next v width hd =>
    unfold characters
    rw [Lexical.characters_of_decode (src.drop pos) v width hd, List.map_cons, List.drop_drop,
      normalize_step]
    simp only [raw_lf]
    dsimp only at h
    split at h
    next hp =>
      cases h
      rw [ite_eq_left hp]
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hp.2
      rw [List.drop_eq_getElem_cons hl, he]
      have hlf := Lexical.decode_ascii 10 (src.drop (pos + width + 1)) (by decide)
      rw [Lexical.characters_of_decode _ _ _ hlf]
      rfl
    next hp =>
      cases h
      rw [ite_eq_right hp]

theorem readCharacter_valid {src : Source} {pos : Nat} (hp : pos < src.length)
    (hv : encoded (src.drop pos)) :
    ∃ c next, readCharacter src pos = .ok (some (c, next)) ∧ encoded (src.drop next) := by
  obtain ⟨cs, hv, eq⟩ := hv
  cases cs with
  | nil =>
    have := congrArg List.length eq
    simp at this
    scalar_tac
  | cons c cs =>
    rw [List.flatMap_cons] at eq
    have hd : decodeAt src pos = some (c, (Lexical.utf8 c).length) :=
      decodeAt_some.mpr ⟨hv c (by simp), ⟨_, eq.symm⟩, rfl⟩
    have rest : src.drop (pos + (Lexical.utf8 c).length) = cs.flatMap Lexical.utf8 := by
      rw [← List.drop_drop, eq, List.drop_left]
    simp only [readCharacter, ite_eq_right hp.ne, hd]
    split
    next h =>
      refine ⟨_, _, rfl, ?_⟩
      have hl := (raw_lf _ _).mpr h.2
      rw [rest] at hl
      cases cs with
      | nil => simp [Lexical.characters, Lexical.characters.go] at hl
      | cons x xs =>
        have hx := hv x (by simp)
        rw [List.flatMap_cons, Lexical.characters_of_decode _ _ _
          (Lexical.decode_of_prefix _ x hx (List.prefix_append _ _))] at hl
        simp at hl
        subst x
        rw [← List.drop_drop, rest, List.flatMap_cons]
        exact ⟨xs, fun y hy => hv y (by simp [hy]), rfl⟩
    next => exact ⟨_, _, rfl, cs, fun x hx => hv x (by simp [hx]), rest⟩

end Spec.Rust

namespace seedbed_rust.input

open Spec.Rust

def specCharacter : core.result.Result (Option (U32 × Usize)) Usize →
    Except Nat (Option (Nat × Nat))
  | .Ok item => .ok (item.map fun p => (p.1.val, p.2.val))
  | .Err pos => .error pos.val

@[step]
theorem read_character_spec (src : Slice U8) (pos : Usize) :
    read_character src pos ⦃ r => specCharacter r = readCharacter (specSource src) pos.val ⦄ := by
  unfold read_character readCharacter
  have hlen : (specSource src).length = src.length := by simp [specSource]
  rw [hlen]
  dsimp only
  split
  · rw [ite_eq_left (show pos.val = src.length by scalar_tac)]
    simp [specCharacter]
  rw [ite_eq_right (show pos.val ≠ src.length by scalar_tac)]
  step as ⟨entry, hs⟩
  rw [← hs]
  cases entry with
  | none => simp [specCharacter]
  | some pair =>
    obtain ⟨value, width⟩ := pair
    have hb := (decodeAt_progress hs.symm).2.2
    rw [hlen] at hb
    step as ⟨next, hn⟩
    by_cases hc : value = 13#u32
    · simp [hc, ← hn]
      step as ⟨byte, he⟩
      unfold readByte at he
      cases byte with
      | none =>
        have h : (specSource src)[next.val]? = none := by simpa using he.symm
        simp [specCharacter, h]
      | some b =>
        obtain ⟨v, h, eq⟩ := Option.map_eq_some_iff.mp he.symm
        simp [specByteStep] at eq
        have test : b.value = 10#u8 ↔ v = 10 := by
          rw [eq.1]
          exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        simp [specCharacter, test, h, eq.2]
        split <;> simp
    · have h : value.val ≠ 13 := fun he => hc (UScalar.eq_of_val_eq he)
      simp [specCharacter, hc, h, hn]

end seedbed_rust.input
