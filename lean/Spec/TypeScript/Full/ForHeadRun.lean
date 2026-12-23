import Spec.TypeScript.Full.StatementConditionRun
import Spec.TypeScript.Full.IterationEval
import Spec.TypeScript.Full.TerminatorStep

namespace Spec.TypeScript.Full

open Initial

def forModifier (src : Source) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  optReply pos (bindReply (importWord src ctx pos .kwAwait) fun word q =>
    .hit (Node.inContext ctx word.span .awaitKeyword .nil) q {})

def forBoundary (src : Source) (ctx : Context) (kw : Token) (aw init : Option Node)
    (pos : Nat) : Reply ForHead :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    let h : ForHead := ⟨kw, aw, init, t⟩
    if h.valid then .hit h pos {} else .fail (.syntaxError t.span.start)

def forInitial (src : Source) (ctx : Context) (call : Call Value) (kw : Token)
    (aw : Option Node) (pos : Nat) : Reply ForHead :=
  bindReply (optReply pos (call .for_init ctx pos)) (forBoundary src ctx kw aw)

def forOpening (src : Source) (ctx : Context) (call : Call Value) (kw : Token)
    (aw : Option Node) (pos : Nat) : Reply ForHead :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    forInitial src ctx call kw aw p

def forHeadReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply ForHead :=
  markReply .for_statement "head" pos
    (bindReply (importWord src ctx pos .kwFor) fun kw q =>
      bindReply (forModifier src ctx q) (forOpening src ctx call kw))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem validate_head (a : Body .for_statement ForHead) :
    eval src call ctx pos (.validate (fun _ h => if h.valid then none else
      some h.boundary.span.start) a) =
      bindReply (eval src call ctx pos a) (fun h q =>
        if h.valid then .hit h q {} else .fail (.syntaxError h.boundary.span.start)) := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit h q tr => cases hv : h.valid <;> simp [hv, bindReply, Derivation.append]

private theorem peek_boundary (kw : Token) (aw init : Option Node) :
    bindReply (eval (owner := .for_statement) src call ctx pos (.peek .normal))
      (fun t q => if (ForHead.mk kw aw init t).valid then
        .hit (ForHead.mk kw aw init t) q {} else .fail (.syntaxError t.span.start)) =
      forBoundary src ctx kw aw init pos := by
  rw [eval, forBoundary]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => exact bindReply_pure _ _ _

theorem eval_forHead :
    eval src call ctx pos forHead = forHeadReply src ctx pos call := by
  rw [forHead, eval_tag, ite_eq_left (by rfl)]
  simp only [validate_head, eval_map, eval_seq, eval_opt, eval_importMap,
    eval_importRequired (k := .leftParen) (by decide), eval_importWord (k := .kwFor) (by decide),
    eval_importWord (k := .kwAwait) (by decide), eval_ref, bindReply_assoc, bindReply_pure,
    peek_boundary, forHeadReply, forModifier, forOpening, forInitial]

theorem forHeadReply_zero {extra : Rule → Bool} {h : ForHead} {q : Nat} {tr : Derivation}
    (hit : eval src (run (incremental extra) src 0) ctx pos forHead = .hit h q tr) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, init⟩ := forHead_hit hit
  cases init

end Spec.TypeScript.Full
