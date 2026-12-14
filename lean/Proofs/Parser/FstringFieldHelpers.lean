import Proofs.Parser.StringValues
import Proofs.Parser.Bridge
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem first_byte_eq (source : Slice U8) (start : Usize) :
    string.first_byte source start ⦃ r =>
      r.val = ((specSrc source)[start.val]?).getD 4294967295 ⦄ := by
  unfold string.first_byte
  dsimp only
  split
  · step as ⟨b, hb⟩
    have hlt : start.val < source.val.length := by
      have := Slice.len_val source
      scalar_tac
    simp only [specSrc, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]
    rw [core.convert.num.FromU32U8.from_val_eq]
    simp [hb]
  · simp only [WP.spec_ok]
    have hge : source.val.length ≤ start.val := by
      have := Slice.len_val source
      scalar_tac
    simp only [specSrc, List.getElem?_map, List.getElem?_eq_none hge, Option.map_none,
      Option.getD_none]
    simp [core.num.U32.MAX, U32.rMax]

theorem after_eq (source : Slice U8) (index : Usize) :
    string.after source index ⦃ r => r.val = Spec.after (specSrc source) index.val ⦄ := by
  unfold string.after
  dsimp only
  split
  · step as ⟨i, hi⟩
    have hlen : (specSrc source).length = source.val.length := by simp [specSrc]
    have := Slice.len_val source
    simp only [Spec.after, hlen]
    split <;> scalar_tac
  · simp only [WP.spec_ok]
    have hlen : (specSrc source).length = source.val.length := by simp [specSrc]
    have := Slice.len_val source
    simp only [Spec.after, hlen]
    split <;> scalar_tac

end seedbed_python.parser
