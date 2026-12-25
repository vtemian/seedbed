import Proofs.TypeScript.Parser.DriverArrowLead
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_read

open Spec.TypeScript

def peekResult : core.result.Result token.Token error.LexError →
    core.result.Result token.Token error.ParseError
  | .Ok item => .Ok item
  | .Err _ => .Err .Miss

theorem peek_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    ∃ item, peek src mode pos = ok (peekResult item) ∧
      Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = specScan item := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  refine ⟨item, ?_, ?_⟩
  · rw [peek, eq, Std.bind_ok]
    cases item <;> rfl
  · rw [hm]
    exact hs.symm

def NamesPost (src : Full.Read.Input) (ctx : Initial.Context) (pos : Usize) (d : Nat) (isAsync : Bool)
    (r : core.result.Result (Option token.Token × token.Token) error.ParseError)
    (answer : Initial.Reply Full.ArrowHead) : Prop :=
  match r with
  | .Ok (modifier, param) =>
    (∀ kw, modifier = some kw → Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos.val .normal = .ok (specToken kw)) ∧
    Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes (parameterPos modifier pos).val .normal = .ok (specToken param) ∧
    ∃ before : Initial.Derivation,
      before.observed = Full.HintReport.bare (modifier.toList.map specToken) ∧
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

theorem names_hit {src : Full.Read.Input} {ctx : Initial.Context} {pos : Usize} {d : Nat}
    {isAsync : Bool} {modifier : Option token.Token} {param : token.Token}
    {before : Initial.Derivation}
    (first : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos.val .normal = .ok (specToken (modifier.getD param)))
    (seen : ∀ kw, modifier = some kw → Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos.val .normal = .ok (specToken kw))
    (input : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes (parameterPos modifier pos).val .normal = .ok (specToken param))
    (parts : Full.arrowModifiersReply src ctx pos.val d isAsync =
      .hit (modifiers ctx pos modifier) (parameterPos modifier pos).val before)
    (tokens : before.observed = Full.HintReport.bare (modifier.toList.map specToken)) :
    NamesPost src ctx pos d isAsync (.Ok (modifier, param))
      (Full.simpleArrowRead src ctx pos.val d isAsync) := by
  refine ⟨seen, input, before, tokens, ?_⟩
  simp only [Full.simpleArrowRead, first, parts, bind_hit]

end seedbed_typescript.parser.driver.arrow_read
