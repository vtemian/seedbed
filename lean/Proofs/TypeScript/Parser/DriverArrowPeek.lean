import Proofs.TypeScript.Parser.DriverArrowLead
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_read

open Spec.TypeScript

def peekResult : core.result.Result token.Token error.LexError →
    core.result.Result token.Token error.ParseError
  | .Ok item => .Ok item
  | .Err _ => .Err .Miss

theorem peek_eq (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    ∃ item, peek src mode pos = ok (peekResult item) ∧
      Initial.scan (specSource src) pos.val .normal ctx.mode = specScan item := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src pos .Normal mode)
  refine ⟨item, ?_, ?_⟩
  · rw [peek, eq, Std.bind_ok]
    cases item <;> rfl
  · rw [hm]
    exact hs.symm

def NamesPost (src : Source) (ctx : Initial.Context) (pos : Usize) (d : Nat) (isAsync : Bool)
    (r : core.result.Result (Option token.Token × token.Token) error.ParseError)
    (answer : Initial.Reply Full.ArrowHead) : Prop :=
  match r with
  | .Ok (modifier, param) =>
    (∀ kw, modifier = some kw → Initial.scan src pos.val .normal ctx.mode = .ok (specToken kw)) ∧
    Initial.scan src (parameterPos modifier pos).val .normal ctx.mode = .ok (specToken param) ∧
    ∃ before : Initial.Derivation, before.tokens = modifier.toList.map specToken ∧
      answer = Initial.prependReply before
        (Full.simpleFinish src ctx (specToken (modifier.getD param)) (modifiers ctx pos modifier)
          (parameterPos modifier pos).val d isAsync)
  | .Err .Miss => Initial.attemptReply answer = .fail .miss
  | .Err .Exhausted => Initial.attemptReply answer = .fail .exhausted
  | .Err _ => False

theorem bind_hit {A B : Type} (x : A) (p : Nat) (tr : Initial.Derivation)
    (next : A → Nat → Initial.Reply B) :
    Initial.bindReply (.hit x p tr) next = Initial.prependReply tr (next x p) := by
  cases h : next x p <;> simp only [Initial.bindReply, Initial.prependReply, h]

theorem names_hit {src : Source} {ctx : Initial.Context} {pos : Usize} {d : Nat}
    {isAsync : Bool} {modifier : Option token.Token} {param : token.Token}
    {before : Initial.Derivation}
    (first : Initial.scan src pos.val .normal ctx.mode = .ok (specToken (modifier.getD param)))
    (seen : ∀ kw, modifier = some kw → Initial.scan src pos.val .normal ctx.mode = .ok (specToken kw))
    (input : Initial.scan src (parameterPos modifier pos).val .normal ctx.mode = .ok (specToken param))
    (parts : Full.arrowModifiersReply src ctx pos.val d isAsync =
      .hit (modifiers ctx pos modifier) (parameterPos modifier pos).val before)
    (tokens : before.tokens = modifier.toList.map specToken) :
    NamesPost src ctx pos d isAsync (.Ok (modifier, param))
      (Full.simpleArrowRead src ctx pos.val d isAsync) := by
  refine ⟨seen, input, before, tokens, ?_⟩
  simp only [Full.simpleArrowRead, first, parts, bind_hit]

end seedbed_typescript.parser.driver.arrow_read
