import Proofs.TypeScript.Check.Correct
import Proofs.TypeScript.Parser.ParseCorrect
import Spec.TypeScript.Checked
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.checked

open Spec.TypeScript parser.file

def CheckedResult (src : Source) (answer : Initial.CheckedReply) :
    core.result.Result tree.Tree CheckedError → Prop
  | .Ok t => ∃ v tr, answer = .hit v src.length tr ∧ FileRel src t v tr
  | .Err (.Parse (.SyntaxError p)) => answer = .fail (.syntaxError p.val)
  | .Err (.Parse (.Lexical e)) => answer = .fail (.lexical (specLexError e))
  | .Err (.Parse .Exhausted) => answer = .fail .exhausted
  | .Err (.Check (.DuplicateJsxAttribute p)) => answer = .violation (.duplicateJsxAttribute p.val)
  | .Err (.Parse .Miss) | .Err (.Parse .TooLarge)
  | .Err (.Check .InvalidTree) | .Err (.Check .InvalidSpan) => False

theorem finish_checked (src : Slice U8) (mode : token.Mode) (answer : Initial.Reply Initial.Node)
    (hp : parse src mode ⦃ r => FileResult (specSource src) answer r ⦄) :
    parse_checked src mode ⦃ r =>
      CheckedResult (specSource src) (Initial.finishChecked (specSource src) answer) r ⦄ := by
  unfold parse_checked
  step with hp as ⟨r, hr⟩
  cases r with
  | Err err =>
    cases err <;> simp [FileResult] at hr <;> simp [hr, Initial.finishChecked, CheckedResult]
  | Ok file =>
    obtain ⟨v, tr, rfl, hf⟩ := hr
    step with check.check_correct src file hf.2.1 as ⟨out, hc⟩
    cases out with
    | Ok u =>
      rw [WP.spec_ok]
      exact ⟨v, tr, by simp [Initial.finishChecked, show Initial.check _ _ = none from hc], hf⟩
    | Err e =>
      cases e <;> simp [check.CheckResult] at hc
      simp [Initial.finishChecked, hc, CheckedResult]

theorem parse_checked_correct (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (room : FileRoom src mode)
    (depth : Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val ≠ .fail .exhausted) :
    parse_checked src mode ⦃ r =>
      CheckedResult (specSource src) (Initial.parseChecked (specSource src) (specMode mode)) r ⦄ :=
  finish_checked src mode _ (parse_file_correct src mode h32 room depth)

end seedbed_typescript.checked
