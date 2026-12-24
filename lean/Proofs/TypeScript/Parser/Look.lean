import Proofs.TypeScript.Lexical.LineBreak
import Proofs.TypeScript.Parser.Terminal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem look_same_line_spec (src : Slice U8) (pos : Usize) (mode : token.Mode)
    (want : Terminal) (owner : Rule) (call : Call Value) :
    look_same_line src pos mode want ⦃ found =>
      eval (owner := owner) (specSource src) call (.root (specMode mode)) pos.val
        (.look (.guard (fun _ t => !t.precedingLineBreak)
          (.tok (specGoal want.goal) (specTokenKind want.kind)))) =
        if found then .hit () pos.val {} else .fail .miss ⦄ := by
  unfold look_same_line
  step as ⟨item, hi⟩
  rw [eval, eval, eval, ← hi]
  cases item with
  | Err e => simp [specScan, Failure.speculate]
  | Ok x =>
    have eof : specTokenKind .Eof = .eof := rfl
    have hx : (specToken x).kind = specTokenKind x.kind := rfl
    simp only [kind_eq, Std.bind_ok, eof, decide_eq_true_eq, specScan, hx]
    by_cases he : specTokenKind x.kind = .eof
    · simp [he, Failure.speculate]
    rw [ite_eq_right he]
    by_cases hk : specTokenKind x.kind = specTokenKind want.kind
    · rw [ite_eq_left hk, ite_eq_left ⟨hk, he⟩]
      step with token.Token.preceding_line_break_spec x as ⟨b, hb⟩
      cases hb' : (specToken x).precedingLineBreak <;> simp [hb, hb', Failure.speculate]
    · simp [hk, Failure.speculate]

end seedbed_typescript.parser
