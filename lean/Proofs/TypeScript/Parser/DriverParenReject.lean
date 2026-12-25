import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverCursorCut
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.ParenArrowRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

def StageFailure (actual : dispatch.StageError) (why : Initial.Failure) : Prop :=
  match actual with
  | .Pending target => why = .pending (rule.decode target)
  | .Parse .Miss => why = .miss
  | .Parse .Exhausted => why = .exhausted
  | .Parse (.Lexical e) => why = .lexical (specLexError e)
  | .Parse (.SyntaxError offset) => why = .syntaxError offset.val
  | .Parse .TooLarge => False

namespace paren_arrow

variable {src : reader.Input} {depth pos : Nat} {s t : full.Parser}

theorem rollback_spec [src.Fresh] (h : s.log.Valid) (ext : full.Extends s t) :
    rollback t s.log.live ⦃ next u => Delivers src depth (cursorPost src pos s (.fail .miss)) next u ⦄ := by
  unfold rollback
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

theorem reject_large [src.Fresh] {lead : Lead} {answer : Initial.Reply Full.Node}
    (ext : full.Extends s t) (size : U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length) :
    reject t lead (.Parse .TooLarge) ⦃ next u => Delivers src depth (cursorPost src pos s answer) next u ⦄ := by
  obtain ⟨q, checkpoint, isAsync, definite⟩ := lead
  cases definite <;> simp only [reject, failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  all_goals exact Delivers.done ⟨ext, size⟩

theorem reject_spec [src.Fresh] {lead : Lead} {ctx : Initial.Context} {call : Initial.Call Full.Value}
    {e : dispatch.StageError} {why : Initial.Failure}
    (h : s.log.Valid) (ext : full.Extends s t) (saved : lead.saved = s.log.live)
    (agree : StageFailure e why) :
    reject t lead e ⦃ next u => Delivers src depth (cursorPost src pos s
      (Full.parenAfterHead src.spec ctx lead.q.pos.val call lead.is_async lead.definite
        (.fail why))) next u ⦄ := by
  obtain ⟨q, checkpoint, isAsync, definite⟩ := lead
  change checkpoint = s.log.live at saved
  subst checkpoint
  cases e with
  | Pending target =>
    simp only [reject]
    apply cursor_pending_spec h ext
    simp only [StageFailure] at agree
    rw [agree]
    cases definite <;> rfl
  | Parse reason =>
    cases reason
    case TooLarge => exact False.elim agree
    all_goals
      simp only [StageFailure] at agree
      subst why
      cases definite
    all_goals simp only [reject, failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    all_goals first
      | exact rollback_spec h ext
      | exact Delivers.done ⟨ext, rfl⟩

end paren_arrow
end seedbed_typescript.parser.driver
