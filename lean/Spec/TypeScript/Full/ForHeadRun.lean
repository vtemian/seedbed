import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementConditionRun
import Spec.TypeScript.Full.IterationEval
import Spec.TypeScript.Full.TerminatorStep

namespace Spec.TypeScript.Full

open Initial

def forModifier (src : Read.Input) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  optReply pos (bindReply (importWord src ctx pos .kwAwait) fun word q =>
    .hit (Node.inContext ctx word.span .awaitKeyword .nil) q {})

def forBoundary (src : Read.Input) (ctx : Context) (kw : Token) (aw init : Option Node)
    (pos : Nat) : Reply ForHead :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    let h : ForHead := ⟨kw, aw, init, t⟩
    if h.valid then .hit h pos {} else .fail (.syntaxError t.span.start)

def forInitial (src : Read.Input) (ctx : Context) (call : Call Value) (kw : Token)
    (aw : Option Node) (pos : Nat) : Reply ForHead :=
  bindReply (optReply pos (call .for_init ctx pos)) (forBoundary src ctx kw aw)

def forOpening (src : Read.Input) (ctx : Context) (call : Call Value) (kw : Token)
    (aw : Option Node) (pos : Nat) : Reply ForHead :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    forInitial src ctx call kw aw p

def forHeadReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply ForHead :=
  markReply .for_statement "head" pos
    (bindReply (importWord src ctx pos .kwFor) fun kw q =>
      bindReply (forModifier src ctx q) (forOpening src ctx call kw))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem validate_head (a : Body .for_statement ForHead) :
    Doc.eval src.entry src.bytes call ctx pos (.validate (fun _ h => if h.valid then none else
      some h.boundary.span.start) a) =
      bindReply (Doc.eval src.entry src.bytes call ctx pos a) (fun h q =>
        if h.valid then .hit h q {} else .fail (.syntaxError h.boundary.span.start)) := by
  rw [Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos a with
  | fail => rfl
  | hit h q tr => cases hv : h.valid <;> simp [hv, bindReply, Derivation.append]

private theorem peek_boundary (kw : Token) (aw init : Option Node) :
    bindReply (Doc.eval (owner := .for_statement) src.entry src.bytes call ctx pos (.peek .normal))
      (fun t q => if (ForHead.mk kw aw init t).valid then
        .hit (ForHead.mk kw aw init t) q {} else .fail (.syntaxError t.span.start)) =
      forBoundary src ctx kw aw init pos := by
  rw [Doc.eval, forBoundary]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => exact bindReply_pure _ _ _

theorem eval_forHead :
    Doc.eval src.entry src.bytes call ctx pos forHead = forHeadReply src ctx pos call := by
  rw [forHead, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [validate_head, Doc.eval_map, Doc.eval_seq, Doc.eval_opt, Doc.eval_importMap,
    eval_importRequired (src := src) (k := .leftParen) (by decide), eval_importWord (src := src) (k := .kwFor) (by decide),
    eval_importWord (src := src) (k := .kwAwait) (by decide), Doc.eval_ref, bindReply_assoc, bindReply_pure,
    peek_boundary, forHeadReply, forModifier]
  rfl

theorem forHeadReply_zero {extra : Rule → Bool} {h : ForHead} {q : Nat} {tr : Derivation}
    (hit : Doc.eval src.entry src.bytes (Read.run (incremental extra) src 0) ctx pos forHead = .hit h q tr) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, init⟩ := forHead_hit hit

end Spec.TypeScript.Full
