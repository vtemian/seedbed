import Proofs.CheckFutureText
import TextEq

open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem same_text_eq (source : Slice U8) (range : text.TextRange) (word : Slice U8) :
    parser.same_text source range word ⦃ r =>
      r = Spec.Check.textIs (parser.specSrc source) (parser.specSpan range) (wordList word) ⦄ := by
  rw [← text_is_eq_same_text]
  exact text_is_eq source range word

end seedbed_python.checkpass
