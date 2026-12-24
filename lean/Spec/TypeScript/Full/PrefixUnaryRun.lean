import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Rules.Update

namespace Spec.TypeScript.Full

open Initial

def prefixResult (ctx : Context) (r : Rule) (label : String) (kind : TokenKind)
    (h : kind ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (pos : Nat) (t : Token) (child : Reply Node) : Reply Node :=
  match cutReply t.span.stop child with
  | .fail why => .fail why
  | .hit operand stop tr =>
    .hit (Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .prefixUnaryExpression
      (.token kind h (.child operand .nil))) stop
      ⟨t :: tr.tokens, ⟨r, label, pos, stop⟩ :: tr.marks⟩

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}
  {r : Rule} {label : String}

theorem prefixResult_choice {kind : TokenKind}
    {h : kind ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang]}
    (child rest : Reply Node) :
    choiceReply (prefixResult ctx r label kind h pos t child) rest =
      prefixResult ctx r label kind h pos t child := by
  cases child with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_prefixUnary (name : Alternative r) (op : TokenKind)
    (ok : op ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (arg : Body r Node) (active : enabled r name ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (prefixUnary name op ok arg) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok first =>
        if first.kind = op then
          prefixResult ctx r name.val op ok pos first (Doc.eval src.entry src.bytes call ctx first.span.stop arg)
        else .fail .miss := by
  have ne : op ≠ .eof := by
    intro eq
    subst op
    simp at ok
  rw [prefixUnary, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases hk : first.kind = op
    · have he : first.kind ≠ .eof := fun eq => ne (hk.symm.trans eq)
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, Doc.eval_cut, prefixResult]
      cases cutReply first.span.stop (Doc.eval src.entry src.bytes call ctx first.span.stop arg) <;> rfl
    · simp [hk, markReply]

inductive UpdateOp where
  | increment | decrement
  deriving BEq, DecidableEq, Repr

def UpdateOp.kind : UpdateOp → TokenKind
  | .increment => .increment
  | .decrement => .decrement

def UpdateOp.preLabel : UpdateOp → String
  | .increment => "pre_increment"
  | .decrement => "pre_decrement"

def UpdateOp.postLabel : UpdateOp → String
  | .increment => "post_increment"
  | .decrement => "post_decrement"

theorem UpdateOp.prefixKind (op : UpdateOp) :
    op.kind ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang] := by
  cases op <;> decide

theorem UpdateOp.postfixKind (op : UpdateOp) : op.kind ∈ [TokenKind.increment, .decrement] := by
  cases op <;> decide

def updateOp (k : TokenKind) : Option UpdateOp :=
  if k = .increment then some .increment
  else if k = .decrement then some .decrement
  else none

theorem updateOp_kind {op : UpdateOp} {k : TokenKind} (hit : updateOp k = some op) :
    k = op.kind := by
  unfold updateOp at hit
  split at hit
  next inc => cases hit; exact inc
  · split at hit
    next dec => cases hit; exact dec
    · contradiction

theorem UpdateOp.not_eof (op : UpdateOp) : op.kind ≠ .eof := by cases op <;> decide

def updatePrefix (ctx : Context) (pos : Nat) (op : UpdateOp) (first : Token) (child : Reply Node) :
    Reply Node :=
  prefixResult ctx .update_expression op.preLabel op.kind op.prefixKind pos first child

end Spec.TypeScript.Full
