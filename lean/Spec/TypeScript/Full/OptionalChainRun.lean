import Spec.TypeScript.Full.OptionalContinuationRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def chainRest (src : Source) (ctx : Context) (call : Call Value) (c : Chain Node) (pos : Nat)
    (fuel : Nat) : Reply (Chain Node) :=
  match gather (optionalContinuation src ctx call) pos fuel with
  | .fail why => .fail why
  | .hit xs q tr => .hit { c with rest := c.rest ++ xs.flatten } q tr

def chainLead (ctx : Context) (t : Token) (a : Access) (q : Nat) : Chain Node :=
  ⟨Node.inContext ctx t.span .questionDotToken .nil, ⟨a, q⟩, []⟩

def chainTrace (pos : Nat) (t : Token) (q : Nat) (tr : Derivation) : Derivation :=
  ⟨t :: tr.tokens, ⟨.optional_chain, "start", pos, q⟩ :: tr.marks⟩

def chainBody (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) (t : Token) :
    Reply (Chain Node) :=
  match cutReply t.span.stop (call .optional_suffix ctx t.span.stop) with
  | .fail why => .fail why
  | .hit a q tr => prependReply (chainTrace pos t q tr)
    (chainRest src ctx call (chainLead ctx t a q) q (src.length - q + 1))

def chainEntry (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) : Reply (Chain Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .questionDot then chainBody src ctx call pos t else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos q fuel : Nat}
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
    run (incremental extra) src (d + 1) .optional_chain ctx pos =
      chainEntry src ctx (run (incremental extra) src d) pos := by
  rw [run, incremental_step (body := optionalChain) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos optionalChain = chainEntry src ctx read pos
  rw [optionalChain, eval, eval, chainStart, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
    eval, tok, eval, chainEntry]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases start : t.kind = .questionDot
    case neg => simp [start, markReply]
    have ne : t.kind ≠ .eof := by rw [start]; decide
    simp only [ite_eq_left (And.intro start ne), ite_eq_left start, takenSuffix,
      eval_cut, eval_ref, chainBody]
    rw [eval, eval, eval_cut, eval_ref]
    cases cutReply t.span.stop (read .optional_suffix ctx t.span.stop) with
    | fail => rfl
    | hit a q last =>
      simp only [eval_here, markReply, eval_many, eval_chainContinuation, chainRest]
      cases gather (optionalContinuation src ctx read) q (src.length - q + 1) <;>
        simp [chainLead, chainTrace, Derivation.append, prependReply]

end Spec.TypeScript.Full
