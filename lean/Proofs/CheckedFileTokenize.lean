import Proofs.CheckedFile
import Proofs.Lexical.LineLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem tokenize_then_parse_checked_correct (source : Slice U8) (h32 : U32.max < Usize.max)
    (hsize : 2 * source.length + 4 ≤ Usize.max) :
    lexer.tokenize source ⦃ r =>
      specResult r = Spec.Lexical.tokens (specSrc source) ∧
      ∀ tokens, r = .Ok tokens →
        check.parse_checked source (alloc.vec.Vec.deref tokens) ⦃ t =>
          CheckedAgrees source (alloc.vec.Vec.deref tokens) t ⦄ ⦄ :=
  WP.spec_mono (WP.spec_and (Proofs.Lexical.Lines.tokenize_correct source (by scalar_tac))
    (lexer.tokenize_count source (by scalar_tac))) (fun r h => by
    obtain ⟨hc, hw⟩ := h
    refine ⟨hc, fun tokens hr => ?_⟩
    subst hr
    refine parse_checked_correct source _ h32 ?_
    have h2 := hw.2
    simp only [Slice.length, vec_deref_length]
    scalar_tac)

end seedbed_python.checkpass
