import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.OptionalContinuationRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def chainRest (src : Read.Input) (ctx : Context) (call : Call Value) (c : Chain Node) (pos : Nat)
    (fuel : Nat) : Reply (Chain Node) :=
  match gather (optionalContinuation src ctx call) pos fuel with
  | .fail why => .fail why
  | .hit xs q tr => .hit { c with rest := c.rest ++ xs.flatten } q tr

def chainLead (ctx : Context) (t : Token) (a : Access) (q : Nat) : Chain Node :=
  ⟨Node.inContext ctx t.span .questionDotToken .nil, ⟨a, q⟩, []⟩

def chainTrace (pos : Nat) (t : Token) (q : Nat) (tr : Derivation) : Derivation :=
  ⟨t :: tr.tokens, ⟨.optional_chain, "start", pos, q⟩ :: tr.marks⟩

def chainBody (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) (t : Token) :
    Reply (Chain Node) :=
  match cutReply t.span.stop (call .optional_suffix ctx t.span.stop) with
  | .fail why => .fail why
  | .hit a q tr => prependReply (chainTrace pos t q tr)
    (chainRest src ctx call (chainLead ctx t a q) q (src.bytes.length - q + 1))

def chainEntry (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) : Reply (Chain Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .questionDot then chainBody src ctx call pos t else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos q fuel : Nat}
  {extra : Rule → Bool} {c : Chain Node} {tr : Derivation} {xs : List Suffix} {why : Failure}

theorem chainRest_fail
    (failed : optionalContinuation src ctx call pos = .fail why) :
    chainRest src ctx call c pos (fuel + 1) =
      if why = .miss then .hit c pos {} else .fail why := by
  cases why <;> simp [chainRest, gather, failed]

theorem chainRest_hit
    (hit : optionalContinuation src ctx call pos = .hit xs q tr) (lt : pos < q) :
    chainRest src ctx call c pos (fuel + 1) =
      prependReply tr (chainRest src ctx call { c with rest := c.rest ++ xs } q fuel) := by
  simp only [chainRest, gather, hit, ite_eq_right (Nat.not_le.mpr lt)]
  cases gather (optionalContinuation src ctx call) q fuel <;>
    simp [prependReply, List.append_assoc]

theorem run_incremental_optional_chain (d : Nat) (on : extra .optional_chain = true) :
    Read.run (incremental extra) src (d + 1) .optional_chain ctx pos =
      chainEntry src ctx (Read.run (incremental extra) src d) pos := by
  rw [Read.incremental_step on (JavaScript.grammar_optional_chain src.language) (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos (optionalChain src.language.typed) = chainEntry src ctx read pos
  rw [optionalChain, Doc.eval, Doc.eval, chainStart, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
    Doc.eval, tok, Doc.eval, chainEntry]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases start : t.kind = .questionDot
    case neg => simp [start, markReply]
    have ne : t.kind ≠ .eof := by rw [start]; decide
    simp only [ite_eq_left (And.intro start ne), ite_eq_left start, takenSuffix,
      chainBody]
    rw [Doc.eval, Doc.eval, Doc.eval_cut, Doc.eval_ref]
    cases cutReply t.span.stop (read .optional_suffix ctx t.span.stop) with
    | fail => rfl
    | hit a q last =>
      simp only [Doc.eval_here, markReply, Doc.eval_many, eval_chainContinuation (src := src), chainRest]
      cases gather (optionalContinuation src ctx read) q (src.bytes.length - q + 1) <;>
        simp [chainLead, chainTrace, Derivation.append, prependReply]

end Spec.TypeScript.Full
