import SeedbedTypeScript.Funs
import Spec.TypeScript.Source
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

def specSource (source : Slice U8) : Spec.TypeScript.Source :=
  source.val.map (·.val)

def specByteStep (s : source.ByteStep) : Spec.TypeScript.ByteStep :=
  ⟨s.value.val, s.next.val⟩

@[step]
theorem source.read_byte_spec (src : Slice U8) (pos : Usize) :
    source.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.TypeScript.readByte (specSource src) pos.val ⦄ := by
  unfold source.read_byte Spec.TypeScript.readByte specSource
  dsimp only
  split
  next =>
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    have hnext : p.val = pos.val + 1 := by scalar_tac
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
    simp [specByteStep, hb, hnext]
  next =>
    simp only [WP.spec_ok]
    rw [List.getElem?_eq_none (by simp; scalar_tac)]
    rfl

end seedbed_typescript
