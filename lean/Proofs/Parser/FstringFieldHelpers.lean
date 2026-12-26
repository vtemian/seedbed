import Proofs.Parser.StringValues
import Proofs.Parser.Bridge
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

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
