import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeCloseRun

namespace Spec.TypeScript.Full

open Initial

def typeGroupFinish (src : Read.Input) (ctx : Context) (pos : Nat) (left : Token) (child : Reply Node) :
    Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value q first =>
    match typeCloseReply src ctx q .rightParen with
    | .fail why => .fail why
    | .hit right stop last =>
      .hit (Node.inContext ctx ⟨left.span.start, right.span.stop⟩ .parenthesizedType (.child value .nil))
        stop ⟨left :: (first.tokens ++ last.tokens),
          ⟨.parenthesized_type, "group", pos, stop⟩ :: (first.marks ++ last.marks)⟩

def typeGroupReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then typeGroupFinish src ctx pos left (child left.span.stop)
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

theorem eval_parenthesizedType :
    Doc.eval src.entry src.bytes call ctx pos parenthesizedType = typeGroupReply src ctx pos (call .type ctx) := by
  rw [parenthesizedType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
    Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, typeGroupReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_ref, typeGroupFinish]
      cases cutReply left.span.stop (call .type ctx left.span.stop) with
      | fail => rfl
      | hit value q first =>
        simp only [Doc.eval_cut, typeParenClose, eval_typeCloseReply (src := src) (kind := .rightParen) (by decide)]
        cases close : typeCloseReply src ctx q .rightParen with
        | fail why =>
          cases why <;> first | rfl | exact False.elim (typeCloseReply_committed close)
        | hit => simp [markReply, cutReply, Enclosed.span, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_parenthesized_type (d : Nat) (on : extra .parenthesized_type = true) :
    Read.run (incremental extra) src (d + 1) .parenthesized_type ctx pos =
      typeGroupReply src ctx pos (Read.run (incremental extra) src d .type ctx) := by
  rw [Read.incremental_step (body := parenthesizedType) on rfl (by decide), Read.eval]
  exact eval_parenthesizedType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
