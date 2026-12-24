import Proofs.TypeScript.Lexical.TemplateLiteral
import Spec.TypeScript.Lexical.TemplatePiece
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

private theorem piece_summary (src : Source) (pos : Nat) (continuation tagged : Bool)
    (delimiter : Spec.TypeScript.TemplateDelimiter) :
    (templatePiece src pos continuation tagged delimiter).map (Option.map summary) =
      ((templateLiteral src pos continuation tagged).map (Option.map summary)).map
        (Option.filter fun s => s.2.2.1 == delimiter) := by
  unfold templatePiece
  cases templateLiteral src pos continuation tagged with
  | error => rfl
  | ok opt => simp only [Except.map, Option.filter_map, Function.comp_def, summary]

private theorem read_piece_spec (src : Slice U8) (pos : Usize) (continuation tagged : Bool)
    (delimiter : TemplateDelimiter) :
    template_piece src pos continuation tagged delimiter ⦃ r => specLex (Option.map specLiteral) r =
      (templatePiece (specSource src) pos.val continuation tagged (specDelimiter delimiter)).map
        (Option.map summary) ⦄ := by
  unfold template_piece
  step with read_template_spec src pos continuation tagged as ⟨entry, he⟩
  rw [piece_summary, ← he]
  rcases entry with (_ | literal) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map]
  obtain ⟨_, _, d, _⟩ := literal
  cases d <;> cases delimiter <;> simp [specLiteral, specDelimiter, Option.filter]

private theorem template_piece_spec (src : Slice U8) (pos : Usize) (continuation tagged : Bool)
    (delimiter : TemplateDelimiter) :
    template_piece src pos continuation tagged delimiter ⦃ r => TemplatePost src r
      (templatePiece (specSource src) pos.val continuation tagged (specDelimiter delimiter)) ⦄ := by
  apply WP.spec_mono (read_piece_spec src pos continuation tagged delimiter)
  exact fun _ he => TemplatePost.of_summary he (fun _ h => (templatePiece_some.mp h).1)

theorem scan_no_substitution_template_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_no_substitution_template src pos tagged ⦃ r =>
      TemplatePost src r (noSubstitutionTemplate (specSource src) pos.val tagged) ⦄ :=
  template_piece_spec src pos false tagged .Backtick

theorem scan_template_head_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_head src pos tagged ⦃ r =>
      TemplatePost src r (templateHead (specSource src) pos.val tagged) ⦄ :=
  template_piece_spec src pos false tagged .Substitution

theorem scan_template_middle_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_middle src pos tagged ⦃ r =>
      TemplatePost src r (templateMiddle (specSource src) pos.val tagged) ⦄ :=
  template_piece_spec src pos true tagged .Substitution

theorem scan_template_tail_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_tail src pos tagged ⦃ r =>
      TemplatePost src r (templateTail (specSource src) pos.val tagged) ⦄ :=
  template_piece_spec src pos true tagged .Backtick

end seedbed_typescript.scanner.template
