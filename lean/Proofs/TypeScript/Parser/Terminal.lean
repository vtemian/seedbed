import Proofs.TypeScript.Lexical.Scan
import Proofs.TypeScript.Parser.Trace
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Eval
import Spec.TypeScript.Tree
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def TerminalPost (log : trace.Trace) (r : core.result.Result text.Span error.ParseError)
    (out : trace.Trace) (answer : Reply Token) : Prop :=
  out.Valid ∧
  match r with
  | .Err .Miss => out = log ∧ answer = .fail .miss
  | .Err (.SyntaxError _) => False
  | .Err .Exhausted => False
  | .Err (.Lexical e) => out = log ∧ answer = .fail (.lexical (specLexError e))
  | .Err .TooLarge => out = log ∧ log.live.val = Usize.max ∧
      ∃ item, answer = .hit item item.span.stop { tokens := [item] }
  | .Ok span => ∃ item : token.Token, item.span = span ∧
      out.tokens = log.tokens ++ [item] ∧
      answer = .hit (specToken item) span.stop.val { tokens := [specToken item] }

theorem TerminalPost.prefix {log r out answer} (h : TerminalPost log r out answer) :
    log.tokens <+: out.tokens := by
  have hr := h.2
  cases r with
  | Err e => cases e <;> first | exact False.elim hr | rw [hr.1]
  | Ok span =>
    obtain ⟨item, _, ht, _⟩ := hr
    rw [ht]
    exact List.prefix_append ..

theorem terminal_spec (src : Slice U8) (log : trace.Trace) (pos : Usize) (mode : token.Mode)
    (want : Terminal) (h : log.Valid) (owner : Rule) (call : Call Value) :
    terminal src log pos mode want ⦃ r out =>
      TerminalPost log r out (eval (specSource src) call (.root (specMode mode)) pos.val
        (.tok (owner := owner) (specGoal want.goal) (specTokenKind want.kind))) ⦄ := by
  unfold terminal
  step as ⟨item, hi⟩
  rw [eval, ← hi]
  cases item with
  | Err e => simp [TerminalPost, h, specScan]
  | Ok x =>
    have eof : specTokenKind .Eof = .eof := rfl
    have hx : (specToken x).kind = specTokenKind x.kind := rfl
    simp only [kind_eq, Std.bind_ok, eof, decide_eq_true_eq, specScan, hx]
    by_cases he : specTokenKind x.kind = .eof
    · simp [he, TerminalPost, h]
    rw [ite_eq_right he]
    by_cases hk : specTokenKind x.kind = specTokenKind want.kind
    · rw [ite_eq_left hk, ite_eq_left ⟨hk, he⟩]
      step with trace.Trace.trace_push_spec log x h as ⟨result, out, hp⟩
      rcases hp with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          TerminalPost, h, hl]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
        exact ⟨hv, x, rfl, ht, rfl⟩
    · simp [hk, TerminalPost, h]

end seedbed_typescript.parser
