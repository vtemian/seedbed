import Proofs.TypeScript.Parser.ParserReader
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

@[step]
theorem probe_spec (src : Input) [src.Fresh] (pos : Usize) (mode : token.Mode) :
    probe src pos mode ⦃ next =>
      next.val = Full.Read.probe src.spec pos.val (specMode mode) ⦄ := by
  unfold probe Full.Read.probe Initial.Doc.Reader.probe
  step with Reader.star_spec ⟨mode, src.entry⟩ src pos as ⟨star, h⟩
  change star.map specToken =
    Initial.Doc.Reader.star ⟨specMode mode, src.spec.entry⟩ src.spec.bytes pos.val at h
  rw [← h]
  cases star <;> rw [WP.spec_ok] <;> rfl

theorem probe_plain_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    probe ⟨src, none, none, none⟩ pos mode ⦃ next => next.val = pos.val ⦄ :=
  probe_spec ⟨src, none, none, none⟩ pos mode

end seedbed_typescript.parser.reader
