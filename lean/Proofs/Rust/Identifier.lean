import Proofs.Rust.Unicode
import Proofs.Rust.Utf8
import Proofs.Rust.Word
import Spec.Rust.Identifier
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem identifierScalar_ascii {c : Nat} (h : c < 128) (first : Bool) :
    identifierScalar c first = asciiWordByte c first := by
  have all : (List.range 128).all (fun n =>
      (identifierScalar n true == asciiWordByte n true) &&
      (identifierScalar n false == asciiWordByte n false)) = true := by decide +kernel
  have hs := List.all_eq_true.mp all c (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  cases first
  · exact hs.2
  · exact hs.1

theorem identifierScalar_nonascii {src : Source} {pos byte c width : Nat}
    (b : src[pos]? = some byte) (hb : 128 ≤ byte)
    (hd : decodeAt src pos = some (c, width)) (first : Bool) :
    identifierScalar c first = if first then xidStart c else xidContinue c := by
  have hn : c ≠ 95 := by
    rintro rfl
    obtain ⟨suffix, hs⟩ := (decodeAt_some.mp hd).2.1
    obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp b
    rw [List.drop_eq_getElem_cons hp, he] at hs
    change 95 :: suffix = byte :: _ at hs
    have := (List.cons.inj hs).1
    scalar_tac
  have he : (c == 95) = false := by
    apply Bool.eq_false_iff.mpr
    simpa using hn
  simp [identifierScalar, he]

theorem identifierStep_ascii {src : Source} {pos byte : Nat}
    (h : src[pos]? = some byte) (ha : byte < 128) (first : Bool) :
    identifierStep src pos first = if asciiWordByte byte first then some (pos + 1) else none := by
  obtain ⟨hp, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [identifierStep, decodeAt, List.drop_eq_getElem_cons hp, hx, Spec.Lexical.decode_ascii _ _ ha]
  simp [identifierScalar_ascii ha]

theorem identifierStep_nonascii {src : Source} {pos byte : Nat}
    (h : src[pos]? = some byte) (ha : 128 ≤ byte) (first : Bool) :
    identifierStep src pos first = xidStep src pos first := by
  unfold identifierStep xidStep
  cases hd : decodeAt src pos with
  | none => rfl
  | some p =>
    obtain ⟨c, width⟩ := p
    simp [identifierScalar_nonascii h ha hd first]

theorem identifierStep_progress {src : Source} {pos next : Nat} {first : Bool}
    (h : identifierStep src pos first = some next) :
    pos < next ∧ next ≤ src.length := by
  unfold identifierStep at h
  split at h
  · contradiction
  next c width hd =>
    have := decodeAt_progress hd
    split at h <;> cases h
    constructor <;> scalar_tac

private theorem identifierBytes_tail (cs : List (Nat × Nat)) :
    identifierBytes cs false = ((cs.takeWhile fun entry => xidContinue entry.1).map Prod.snd).sum := by
  cases cs with
  | nil => rfl
  | cons p rest =>
    obtain ⟨c, width⟩ := p
    cases h : xidContinue c <;> simp [identifierBytes, identifierScalar, h]

theorem identifierEnd_step (src : Source) (pos : Nat) (first : Bool) :
    identifierEnd src pos first =
      match identifierStep src pos first with
      | none => pos
      | some next => identifierEnd src next false := by
  unfold identifierEnd identifierStep
  cases hd : decodeAt src pos with
  | none => rw [Lexical.characters_of_decode_none (src.drop pos) hd]; rfl
  | some p =>
    obtain ⟨c, width⟩ := p
    rw [Lexical.characters_of_decode (src.drop pos) c width hd]
    cases h : identifierScalar c first
    · simp [identifierBytes, h]
    · simp only [h, ↓reduceIte]
      rw [List.drop_drop, identifierBytes_tail]
      simp [identifierBytes, h, Nat.add_assoc]

inductive IdentifierRun (src : Source) : Nat → Bool → Nat → Prop
  | stop {pos first} (miss : identifierStep src pos first = none) : IdentifierRun src pos first pos
  | more {pos first c width stop} (read : decodeAt src pos = some (c, width))
      (hit : identifierScalar c first = true) (rest : IdentifierRun src (pos + width) false stop) :
      IdentifierRun src pos first stop

theorem identifierEnd_run (src : Source) (pos : Nat) (first : Bool) :
    IdentifierRun src pos first (identifierEnd src pos first) := by
  rw [identifierEnd_step]
  cases hd : decodeAt src pos with
  | none => simp only [identifierStep, hd]; exact .stop (by simp [identifierStep, hd])
  | some p =>
    obtain ⟨c, width⟩ := p
    have := decodeAt_progress hd
    cases h : identifierScalar c first
    · have miss : identifierStep src pos first = none := by simp [identifierStep, hd, h]
      rw [miss]
      exact .stop miss
    · simp only [identifierStep, hd, h, ↓reduceIte]
      exact .more hd h (identifierEnd_run src (pos + width) false)
termination_by src.length - pos
decreasing_by scalar_tac

theorem IdentifierRun.exact_end {src : Source} {pos stop : Nat} {first : Bool}
    (h : IdentifierRun src pos first stop) : identifierEnd src pos first = stop := by
  induction h with
  | stop miss => rw [identifierEnd_step, miss]
  | more read hit _ ih =>
    rw [identifierEnd_step]
    simpa [identifierStep, read, hit] using ih

theorem IdentifierRun.bounds {src : Source} {pos stop : Nat} {first : Bool}
    (h : IdentifierRun src pos first stop) : pos ≤ stop ∧ (pos < stop → stop ≤ src.length) := by
  induction h with
  | stop => simp
  | more read _ _ ih =>
    have := decodeAt_progress read
    constructor <;> scalar_tac

end Spec.Rust

namespace seedbed_rust.word

open Spec.Rust

@[step]
theorem unicode_step_spec (src : Slice U8) (pos : Usize) (first : Bool) :
    unicode_step src pos first ⦃ r =>
      r.map (·.val) = xidStep (specSource src) pos.val first ⦄ := by
  unfold unicode_step xidStep
  step as ⟨decoded, he⟩
  rw [← he]
  cases decoded with
  | none => simp
  | some p =>
    obtain ⟨code, width⟩ := p
    have hd : decodeAt (specSource src) pos.val = some (code.val, width.val) := he.symm
    have bound : pos.val + width.val ≤ src.length := by
      simpa [specSource] using (decodeAt_progress hd).2.2
    cases first <;> simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte] <;> step as ⟨b, hs⟩
    all_goals
      rw [← hs]
      cases b
      · simp
      · simp only [↓reduceIte]
        step as ⟨next, hn⟩
        simp [hn]

@[step]
theorem identifier_step_spec (src : Slice U8) (pos : Usize) (first : Bool) :
    identifier_step src pos first ⦃ r =>
      r.map (·.val) = identifierStep (specSource src) pos.val first ⦄ := by
  have hl : (specSource src).length = src.length := by simp [specSource]
  unfold identifier_step
  dsimp only
  split
  · have he : (specSource src).drop pos.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    rw [identifierStep, decodeAt, he]
    simp only [WP.spec_ok]
    rfl
  · step as ⟨byte, hb⟩
    have h : (specSource src)[pos.val]? = some byte.val := by
      rw [specSource, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
      simp [hb]
    step as ⟨b, he⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rw [identifierStep_ascii h (by scalar_tac), ← he]
        simp
      · rw [identifierStep_nonascii h (by scalar_tac)]
        exact unicode_step_spec src pos first
    · have ha : byte.val < 128 := by
        have hit := he.symm
        simp [asciiWordByte] at hit
        scalar_tac
      rw [identifierStep_ascii h ha, ← he]
      simp only [↓reduceIte]
      step as ⟨next, hn⟩
      simp [hn]

theorem identifier_or_keyword_end_loop_spec (first : Bool) (src : Slice U8) (pos : Usize) :
    identifier_or_keyword_end_loop first src pos ⦃ r =>
      r.val = identifierEnd (specSource src) pos.val first ⦄ := by
  unfold identifier_or_keyword_end_loop
  step as ⟨entry, he⟩
  rw [identifierEnd_step, ← he]
  cases entry with
  | none => simp
  | some next =>
    have := identifierStep_progress (show identifierStep (specSource src) pos.val first =
      some next.val from he.symm)
    exact identifier_or_keyword_end_loop_spec false src next
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem identifier_or_keyword_end_spec (src : Slice U8) (pos : Usize) :
    identifier_or_keyword_end src pos ⦃ r =>
      r.val = identifierOrKeywordEnd (specSource src) pos.val ⦄ :=
  identifier_or_keyword_end_loop_spec true src pos

end seedbed_rust.word
