import NativeAscii
import Proofs.Lexical.DeclarationScan
open Aeneas Aeneas.Std Result seedbed_python.lexer
open NativeAscii Proofs.Lexical.Lines

namespace NativeBlock

def readsBlock (source : Slice U8) (pos : Usize) (v : Bool) : Prop :=
  encoding.ascii_block source pos ⦃ r => r = v ⦄

theorem readAt (source : Slice U8) (i : Nat) (hi : i < source.val.length) :
    readByte (sourceBytes source) i = source.val[i].val := by
  simp [readByte, sourceBytes, seedbed_python.parser.specSrc, List.getD_eq_getElem?_getD, hi]

theorem blockAt (source : Slice U8) (pos : Usize) (v : Bool)
    (inside : Nat.ble pos.val (sourceBytes source).length = true)
    (same : v = true ↔ Nat.ble (pos.val + 32) (sourceBytes source).length = true ∧
      ∀ j, Nat.ble (j + 1) 32 = true →
        Nat.ble 1 (readByte (sourceBytes source) (pos.val + j)) = true ∧
        Nat.ble (readByte (sourceBytes source) (pos.val + j) + 1) 128 = true) :
    readsBlock source pos v := by
  have lengthEq : (sourceBytes source).length = source.length := specSrc_length source
  simp only [Nat.ble_eq, lengthEq] at inside same
  apply WP.spec_mono (encoding.ascii_block_spec source pos inside)
  intro x hx
  rw [Bool.eq_iff_iff, hx, same]
  constructor
  · rintro ⟨fits, all⟩
    refine ⟨fits, fun j hj => ?_⟩
    have hi : pos.val + j < source.val.length := by scalar_tac
    rw [readAt _ _ hi]
    obtain ⟨lo, high⟩ := all (pos.val + j) hi (by scalar_tac) (by scalar_tac)
    exact ⟨Nat.pos_of_ne_zero lo, high⟩
  · rintro ⟨fits, all⟩
    refine ⟨fits, fun i hi lo high => ?_⟩
    have hp := all (i - pos.val) (by scalar_tac)
    rw [Nat.add_sub_of_le lo, readAt _ _ hi] at hp
    exact ⟨Nat.ne_of_gt hp.1, hp.2⟩

end NativeBlock
