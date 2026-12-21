import Proofs.TypeScript.Lexical.NameToken
import Proofs.TypeScript.Lexical.TemplateRead
import Spec.TypeScript.Lexical.TemplateToken
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem template_lead_spec (byte : U8) (goal : token.Goal) :
    template_lead byte goal ⦃ r => r = Initial.templateLead byte.val (specGoal goal) ⦄ := by
  unfold template_lead Initial.templateLead
  simp only [u8_eq_iff]
  split
  · simp_all
  split
  · cases goal <;> simp_all [specGoal]
  · simp_all

@[step]
theorem template_tagged_spec (continuation : Bool) (goal : token.Goal) :
    template_tagged continuation goal ⦃ r => r = Initial.templateTagged continuation (specGoal goal) ⦄ := by
  cases continuation <;> cases goal <;> simp [template_tagged, Initial.templateTagged, specGoal]

@[step]
theorem template_kind_spec (continuation : Bool) (delimiter : template.TemplateDelimiter) :
    template_kind continuation delimiter ⦃ r => specTokenKind r =
      Initial.templateKind continuation (template.specDelimiter delimiter) ⦄ := by
  cases continuation <;> cases delimiter <;>
    simp [template_kind, Initial.templateKind, template.specDelimiter, specTokenKind]

@[step]
theorem template_lexeme_spec (src : Slice U8) (pos : Usize) (continuation : Bool) (goal : token.Goal) :
    template_lexeme src pos continuation goal ⦃ r => specLex specFlagged r =
      Initial.templateLexeme (specSource src) pos.val continuation (specGoal goal) ⦄ := by
  unfold template_lexeme Initial.templateLexeme
  step as ⟨tagged, ht⟩
  rw [← ht]
  step with template.read_template_spec src pos continuation tagged as ⟨entry, he⟩
  cases hs : templateLiteral (specSource src) pos.val continuation tagged with
  | error d =>
    rw [hs] at he
    cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map] at he ⊢
    exact he
  | ok opt =>
    rw [hs] at he
    cases entry with
    | Err => simp [specLex, Except.map] at he
    | Ok out =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases out <;> cases opt <;> simp [specLex, Except.map, specLexError] at he ⊢
      rename_i actual t
      step as ⟨kind, hk⟩
      have hstop : actual.span.stop.val = t.span.stop := congrArg (fun s : template.Summary => s.1.stop) he
      have hc : actual.continuation = t.continuation := congrArg (fun s : template.Summary => s.2.1) he
      have hd : template.specDelimiter actual.delimiter = t.delimiter :=
        congrArg (fun s : template.Summary => s.2.2.1) he
      have hf : actual.flags.escapes.fixed = t.flags.escapes.fixed :=
        congrArg (fun s : template.Summary => s.2.2.2.escapes.fixed) he
      have hb : actual.flags.escapes.braced = t.flags.escapes.braced :=
        congrArg (fun s : template.Summary => s.2.2.2.escapes.braced) he
      simp [specFlagged, specFlags, hk, hc, hd, hstop, hf, hb]

end seedbed_typescript.scanner
