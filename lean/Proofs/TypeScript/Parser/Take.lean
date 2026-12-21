import Proofs.TypeScript.Parser.Post
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem Parser.parser_take_spec (s : Parser) (src : Slice U8) (pos : Usize)
    (goal : token.Goal) (kind : token.TokenKind) (h : s.log.Valid) (owner : Rule) (call : Call Value) :
    s.take src pos goal kind ⦃ r out =>
      Post true (fun span => span.stop.val) (fun _ span t => t.span = specSpan span ∧
        pos.val < span.stop.val ∧ span.stop.val ≤ (specSource src).length) s r out
        (eval (specSource src) call (.root (specMode s.mode)) pos.val
          (.tok (owner := owner) (specGoal goal) (specTokenKind kind))) ⦄ := by
  unfold Parser.take
  step with terminal_spec src s.log pos s.mode ⟨goal, kind⟩ h owner call as ⟨r, log, hp⟩
  refine ⟨rfl, hp.1, by simp, hp.prefix, ?_⟩
  have hr := hp.2
  cases r with
  | Err e =>
    cases e with
    | Miss => exact ⟨fun _ => congrArg trace.Trace.tokens hr.1, hr.2⟩
    | Lexical e => exact hr.2
    | SyntaxError _ | Exhausted => exact False.elim hr
    | TooLarge =>
      obtain ⟨rfl, hl, _⟩ := hr
      exact Or.inr hl
  | Ok span =>
    obtain ⟨x, rfl, ht, ha⟩ := hr
    refine ⟨specToken x, { tokens := [specToken x] }, ha, ⟨rfl, ?_⟩, by simp [ht]⟩
    rw [eval] at ha
    split at ha
    · contradiction
    next item hs =>
      split at ha
      next hk =>
        cases ha
        exact scan_progress hs hk.2
      · contradiction

end seedbed_typescript.parser
