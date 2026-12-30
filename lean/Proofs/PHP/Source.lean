import SeedbedPHP.Funs
import Spec.PHP.Tags
open Aeneas Aeneas.Std Result

namespace seedbed_php

def specSource (source : Slice U8) : Spec.PHP.Source :=
  source.val.map (·.val)

@[step]
theorem read_byte_spec (source : Slice U8) (pos : Usize) :
    read_byte source pos ⦃ r => r.map (·.val) = Spec.PHP.readByte (specSource source) pos.val ⦄ := by
  unfold read_byte Spec.PHP.readByte specSource
  dsimp only
  split
  next =>
    step as ⟨byte, hbyte⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
    simp [hbyte]
  next =>
    simp only [WP.spec_ok]
    rw [List.getElem?_eq_none (by simp; scalar_tac)]
    rfl

end seedbed_php
