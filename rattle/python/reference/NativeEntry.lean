import NativeText
import Proofs.Lexical.SourceText
open Aeneas Aeneas.Std Result seedbed_python seedbed_python.lexer
open NativeAscii NativeText Proofs.Lexical.Lines Spec.Lexical

namespace NativeEntry

def rejected (source : Slice U8) (e : LexError) : Prop :=
  tokenize source ⦃ r => specResult r = .error e ⦄

theorem rejectEarly (source : Slice U8) (e : LexError)
    (bad : some e = status (sourceBytes source)) : rejected source e := by
  unfold rejected tokenize
  step with check_text_eq source as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  change some e = lexical_source_character (parser.specSrc source) at bad
  rw [← bad] at hr
  rcases r with u | err
  · cases hr
  · rw [cf_of_err _ cf hcf]
    simp only [specCheck, Option.some.injEq] at hr
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specResult, hr]

end NativeEntry
