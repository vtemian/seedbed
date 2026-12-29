import Proofs.Rust.Utf8
import Spec.Rust.Validation
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem prefixBytes_cons (c : Nat) (hs : Lexical.scalar_value c = true) (rest : Source) :
    prefixBytes (Lexical.utf8 c ++ rest) = (Lexical.utf8 c).length + prefixBytes rest := by
  have hd := Lexical.decode_of_prefix _ c hs (List.prefix_append _ rest)
  simp [prefixBytes, Lexical.characters_of_decode _ _ _ hd]

theorem prefixBytes_split (src : Source) :
    ∃ pre rest, src = pre ++ rest ∧ encoded pre ∧ prefixBytes src = pre.length := by
  cases hd : Lexical.decode src with
  | none =>
    exact ⟨[], src, rfl, ⟨[], by simp⟩, by simp [prefixBytes, Lexical.characters_of_decode_none _ hd]⟩
  | some p =>
    obtain ⟨c, width⟩ := p
    obtain ⟨hs, ⟨rest, rfl⟩, rfl⟩ := (Lexical.decode_eq_some _ _ _).mp hd
    obtain ⟨pre, tail, eq, ⟨cs, hv, hc⟩, hlen⟩ := prefixBytes_split rest
    refine ⟨Lexical.utf8 c ++ pre, tail, by rw [eq, List.append_assoc], ?_, ?_⟩
    · refine ⟨c :: cs, ?_, by rw [List.flatMap_cons, hc]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hs
      · exact hv x h
    · rw [prefixBytes_cons _ hs, hlen, List.length_append]
termination_by src.length
decreasing_by
  rw [← ‹Lexical.utf8 c ++ rest = src›, List.length_append]
  have := Lexical.utf8_length_pos c
  scalar_tac

theorem prefixBytes_max (src : Source) (n : Nat) (hn : n ≤ src.length)
    (h : encoded (src.take n)) : n ≤ prefixBytes src := by
  have extend (pre rest : Source) (he : encoded pre) :
      pre.length ≤ prefixBytes (pre ++ rest) := by
    obtain ⟨cs, hv, rfl⟩ := he
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.append_assoc, prefixBytes_cons _ (hv c (by simp)),
        List.length_append]
      exact Nat.add_le_add_left (ih (fun x hx => hv x (by simp [hx]))) _
  have hl := extend _ (src.drop n) h
  simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hn] using hl

theorem prefixBytes_longest (src : Source) :
    prefixBytes src ≤ src.length ∧ encoded (src.take (prefixBytes src)) := by
  obtain ⟨pre, rest, rfl, h, hlen⟩ := prefixBytes_split src
  rw [hlen, List.take_left, List.length_append]
  exact ⟨Nat.le_add_right _ _, h⟩

theorem validateUtf8_ok (src : Source) : validateUtf8 src = none ↔ encoded src := by
  simp only [validateUtf8, validateFrom, List.drop_zero, Nat.zero_add]
  obtain ⟨hl, he⟩ := prefixBytes_longest src
  split
  · have hn := prefixBytes_max src src.length (Nat.le_refl _)
    rw [List.take_length] at hn
    exact iff_of_false (by simp) (fun h => Nat.not_le.mpr ‹_› (hn h))
  · rw [show prefixBytes src = src.length by scalar_tac, List.take_length] at he
    exact iff_of_true rfl he

theorem validateUtf8_error (src : Source) (pos : Nat) :
    validateUtf8 src = some pos ↔ pos < src.length ∧ encoded (src.take pos) ∧
      ∀ n, n ≤ src.length → encoded (src.take n) → n ≤ pos := by
  simp only [validateUtf8, validateFrom, List.drop_zero, Nat.zero_add]
  obtain ⟨hl, he⟩ := prefixBytes_longest src
  constructor
  · split
    · rintro ⟨⟩
      exact ⟨‹_›, he, prefixBytes_max src⟩
    · simp
  · rintro ⟨hp, hv, hm⟩
    have eq := Nat.le_antisymm (hm _ hl he) (prefixBytes_max _ _ hp.le hv)
    rw [eq, ite_eq_left hp]

end Spec.Rust

namespace seedbed_rust.input.utf8

open Spec.Rust

def specValidation : core.result.Result Unit Usize → Option Nat
  | .Ok _ => none
  | .Err pos => some pos.val

theorem validate_utf8_loop_spec (src : Slice U8) (pos : Usize) :
    validate_utf8_loop src pos ⦃ r => specValidation r = validateFrom (specSource src) pos.val ⦄ := by
  unfold validate_utf8_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨o, ho⟩
    cases o with
    | none =>
      have hd := Spec.Lexical.characters_of_decode_none ((specSource src).drop pos.val) ho.symm
      simp [specValidation, validateFrom, prefixBytes, hd, hp]
    | some p =>
      obtain ⟨value, width⟩ := p
      have hd : decodeAt (specSource src) pos.val = some (value.val, width.val) := ho.symm
      obtain ⟨hlo, _, hhi⟩ := decodeAt_progress hd
      step as ⟨next, hn⟩
      have eq : validateFrom (specSource src) pos.val = validateFrom (specSource src) next.val := by
        have hc := Spec.Lexical.characters_of_decode ((specSource src).drop pos.val) _ _ hd
        simp [validateFrom, prefixBytes, hc, hn, List.drop_drop, Nat.add_assoc]
      rw [eq]
      exact validate_utf8_loop_spec src next
  · have h : ¬ pos.val + prefixBytes ((specSource src).drop pos.val) < (specSource src).length := by
      scalar_tac
    simp [specValidation, validateFrom, h]
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem validate_utf8_spec (src : Slice U8) :
    validate_utf8 src ⦃ r => specValidation r = validateUtf8 (specSource src) ⦄ :=
  validate_utf8_loop_spec src 0#usize

theorem validate_utf8_first_error (src : Slice U8) :
    validate_utf8 src ⦃ r =>
      let bytes := specSource src
      match r with
      | .Ok _ => encoded bytes
      | .Err p => p.val < bytes.length ∧ encoded (bytes.take p.val) ∧
        ∀ n, n ≤ bytes.length → encoded (bytes.take n) → n ≤ p.val ⦄ := by
  apply WP.spec_mono (validate_utf8_spec src)
  intro r h
  cases r with
  | Ok _ => exact (validateUtf8_ok _).mp h.symm
  | Err p => exact (validateUtf8_error _ p.val).mp h.symm

end seedbed_rust.input.utf8
