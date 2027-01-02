import Proofs.Rust.Block
import Proofs.Rust.Raw
import Spec.Rust.Lifetime
open Aeneas Aeneas.Std Result

namespace Spec.Rust

def RawLifetimeName (src : Source) (pos stop : Nat) (reserved : Bool) : Prop :=
  src[pos]? = some 39 ∧ RawWord src (pos + 1) stop ∧ src[stop]? ≠ some 39 ∧
    reservedRawName ((src.drop (pos + 3)).take (stop - (pos + 3))) = reserved

theorem RawLifetimeName.boundary {src : Source} {pos stop : Nat} {reserved : Bool}
    (h : RawLifetimeName src pos stop reserved) :
    pos + 3 < stop ∧ stop ≤ src.length ∧ src[stop]? ≠ some 39 ∧
      identifierStep src stop false = none := by
  obtain ⟨le, boundary⟩ := h.2.1.boundary
  exact ⟨h.2.1.2.2.1, le, h.2.2.1, boundary⟩

theorem rawLifetime_result (src : Source) (pos : Nat) :
    match rawLifetime src pos with
    | .ok none => ¬((src[pos]? = some 39 ∧ src[pos + 1]? = some 114) ∧ src[pos + 2]? = some 35)
    | .ok (some stop) => RawLifetimeName src pos stop false
    | .error (.reservedRaw stop) => RawLifetimeName src pos stop true
    | .error (.unknownPrefix stop) =>
        src[pos]? = some 39 ∧ src[pos + 1]? = some 114 ∧ stop = pos + 2 ∧
        src[stop]? = some 35 ∧ identifierStep src (stop + 1) true = none
    | .error (.quotedRaw stop) =>
        ∃ last, src[pos]? = some 39 ∧ RawWord src (pos + 1) last ∧
          src[last]? = some 39 ∧ stop = last + 1 ∧ stop ≤ src.length := by
  unfold rawLifetime
  by_cases introBytes : (src[pos]? = some 39 ∧ src[pos + 1]? = some 114) ∧ src[pos + 2]? = some 35
  · rw [ite_eq_left introBytes]
    dsimp only [identifierOrKeywordEnd]
    have run := identifierEnd_run src (pos + 3) true
    let stop := identifierEnd src (pos + 3) true
    by_cases he : stop = pos + 3
    · rw [ite_eq_left he]
      refine ⟨introBytes.1.1, introBytes.1.2, rfl, introBytes.2, ?_⟩
      change IdentifierRun src (pos + 3) true stop at run
      rw [he] at run
      cases run with
      | stop miss => exact miss
      | more read _ rest =>
        have := decodeAt_progress read
        have := rest.bounds.1
        scalar_tac
    · rw [ite_eq_right he]
      have := run.bounds.1
      have word : RawWord src (pos + 1) stop :=
        ⟨introBytes.1.2, introBytes.2, Nat.lt_of_le_of_ne this (Ne.symm he), run⟩
      by_cases quote : src[stop]? = some 39
      · rw [ite_eq_left quote]
        obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp quote
        exact ⟨stop, introBytes.1.1, word, quote, rfl, len⟩
      · rw [ite_eq_right quote]
        by_cases hr : reservedRawName ((src.drop (pos + 3)).take (stop - (pos + 3))) = true
        · rw [ite_eq_left hr]
          exact ⟨introBytes.1.1, word, quote, hr⟩
        · rw [ite_eq_right hr]
          exact ⟨introBytes.1.1, word, quote, Bool.eq_false_iff.mpr hr⟩
  · rw [ite_eq_right introBytes]
    exact introBytes

end Spec.Rust

namespace seedbed_rust.word

open Spec.Rust

def specLifetimeError : LifetimeError → Spec.Rust.LifetimeError
  | .UnknownPrefix stop => .unknownPrefix stop.val
  | .ReservedRaw stop => .reservedRaw stop.val
  | .QuotedRaw stop => .quotedRaw stop.val

def specRawLifetime : core.result.Result (Option Usize) LifetimeError →
    Except Spec.Rust.LifetimeError (Option Nat)
  | .Ok item => .ok (item.map (·.val))
  | .Err err => .error (specLifetimeError err)

@[step]
theorem raw_lifetime_spec (src : Slice U8) (pos : Usize) :
    raw_lifetime src pos ⦃ r => specRawLifetime r = rawLifetime (specSource src) pos.val ⦄ := by
  unfold raw_lifetime rawLifetime
  step as ⟨entry, he⟩
  change entry.map (·.val) = afterPair (specSource src) pos.val 39 114 at he
  unfold afterPair at he
  split at he
  next pair =>
    obtain ⟨hash, rfl, hhash⟩ := Option.map_eq_some_iff.mp he
    simp only [pair.1, pair.2, true_and, ← hhash]
    step as ⟨body, hb⟩
    cases body with
    | none => simp [specRawLifetime, line.afterByte_none hb]
    | some start =>
      obtain ⟨hp, hs⟩ := line.afterByte_some hb
      have h : start.val = pos.val + 3 := by scalar_tac
      simp only [hp, ↓reduceIte, ← h]
      step as ⟨stop, hend⟩
      rw [← hend]
      split
      · simp [specRawLifetime, specLifetimeError, *]
      next ne =>
        have hn : stop.val ≠ start.val := fun e => ne (UScalar.eq_of_val_eq e)
        simp only [hn, ↓reduceIte]
        step as ⟨close, hc⟩
        cases close with
        | some next =>
          obtain ⟨hq, hex⟩ := line.afterByte_some hc
          simp [specRawLifetime, specLifetimeError, hq, hex]
        | none =>
          have bounds := (identifierEnd_run (specSource src) start.val true).bounds
          unfold identifierOrKeywordEnd at hend
          rw [← hend] at bounds
          have hl : (specSource src).length = src.length := by simp [specSource]
          have := bounds.2 (by scalar_tac)
          step as ⟨bytes, hs, _⟩
          step as ⟨b, hr⟩
          have eq : specSource bytes = ((specSource src).drop start.val).take (stop.val - start.val) := by
            simp only [specSource, hs, List.slice, List.map_take, List.map_drop]
          rw [eq] at hr
          cases b <;> simp [specRawLifetime, specLifetimeError, line.afterByte_none hc, ← hr]
  next miss =>
    have hn := Option.map_eq_none_iff.mp he
    simp [hn, ← and_assoc, miss, specRawLifetime]

end seedbed_rust.word
