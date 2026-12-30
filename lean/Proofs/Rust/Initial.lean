import Proofs.Rust.Trivia
import Proofs.Rust.Word
import Spec.Rust.Initial
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem delimiter_ne_eof {byte : Nat} {kind : TokenKind} (h : delimiter byte = some kind) :
    kind ≠ .eof := by
  unfold delimiter at h
  split at h <;> cases h <;> simp

theorem scanInitial_eof (src : Source) :
    scanInitial src src.length = .ok (some ⟨.eof, src.length, src.length⟩) := by
  simp [scanInitial]

theorem scanInitial_past {src : Source} {pos : Nat} (h : src.length < pos) :
    scanInitial src pos = .ok none := by
  simp [scanInitial, List.getElem?_eq_none h.le, h.ne']

theorem scanInitial_miss {src : Source} {pos : Nat} (hp : pos < src.length) :
    scanInitial src pos = .ok none ↔
      delimiter src[pos] = none ∧ asciiWordEnd src pos true = pos ∧
      triviaToken src pos = .ok none := by
  unfold scanInitial
  rw [List.getElem?_eq_getElem hp]
  dsimp only
  cases delimiter src[pos] <;> by_cases hw : asciiWordEnd src pos true = pos <;> simp [hw]

theorem scanInitial_bounds {src : Source} {pos : Nat} (hp : pos < src.length) :
    match scanInitial src pos with
    | .ok none => True
    | .ok (some t) => t.start = pos ∧ pos < t.stop ∧ t.stop ≤ src.length ∧ t.kind ≠ .eof
    | .error e => pos ≤ e.start ∧ e.start < e.stop ∧ e.stop ≤ src.length := by
  unfold scanInitial
  rw [List.getElem?_eq_getElem hp]
  dsimp only
  cases hd : delimiter src[pos] with
  | some kind => exact ⟨rfl, Nat.lt_succ_self _, hp, delimiter_ne_eof hd⟩
  | none =>
    dsimp only
    by_cases hw : asciiWordEnd src pos true = pos
    · rw [ite_eq_left hw]
      exact triviaToken_bounds src pos
    · rw [ite_eq_right hw]
      have h := (asciiWordEnd_run src pos true).bounds
      have lt := lt_of_le_of_ne h.1 (Ne.symm hw)
      exact ⟨rfl, lt, h.2 lt, by simp⟩

end Spec.Rust

namespace seedbed_rust.initial

open Spec.Rust

@[step]
theorem delimiter_spec (byte : U8) :
    delimiter byte ⦃ r => r.map token.specKind = Spec.Rust.delimiter byte.val ⦄ := by
  unfold delimiter
  split <;> simp only [WP.spec_ok]
  all_goals try rfl
  unfold Spec.Rust.delimiter
  split
  all_goals first | rfl | exfalso; solve_by_elim [UScalar.eq_of_val_eq]

@[step]
theorem scan_initial_spec (src : Slice U8) (pos : Usize) :
    scan_initial src pos ⦃ r => token.specScan pos r = scanInitial (specSource src) pos.val ⦄ := by
  unfold scan_initial
  have hl : (specSource src).length = src.length := by simp [specSource]
  dsimp only
  split
  · split
    · have hp : pos.val = (specSource src).length := by scalar_tac
      rw [hp, scanInitial_eof, ← hp]
      simp [token.specScan, token.specKind]
    · rw [scanInitial_past (by scalar_tac)]
      simp [token.specScan]
  · step as ⟨byte, hb⟩
    step as ⟨kind, hd⟩
    have h : (specSource src)[pos.val]? = some byte.val := by
      rw [specSource, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
      simp [hb]
    rw [scanInitial, h]
    dsimp only
    rw [← hd]
    cases kind with
    | none =>
      simp only [Option.map_none]
      step as ⟨stop, he⟩
      rw [← he]
      split
      next hw =>
        rw [hw, ite_eq_left rfl]
        exact trivia.scan_trivia_spec src pos
      next hw =>
        have hn : stop.val ≠ pos.val := fun e => hw (UScalar.eq_of_val_eq e)
        simp [hn, token.specScan, token.specKind]
    | some k =>
      step as ⟨next, hn⟩
      simp [token.specScan, hn]

end seedbed_rust.initial
