import Spec.TypeScript.Full.TypeParameterRun
import Spec.TypeScript.Full.TypeBoundRun

namespace Spec.TypeScript.Full

open Initial

def finishTypeParameter (ctx : Context) (front : TypeParamLead) (expr : Option Node)
    (stop d : Nat) (next : TokenKind) : Reply Node :=
  if next = .equal then .fail (typePending d)
  else .hit (Node.typeParam ctx front.modifiers front.ident (expr.map Sum.inr) none stop) stop {}

def typeParamOperand (src : Source) (ctx : Context) (front : TypeParamLead) (pos d : Nat)
    (keyword first : Token) (child : Reply Node) : Reply Node :=
  match child with
  | .fail .miss => .fail (.syntaxError (if first.kind == .eof then keyword.span.stop else first.span.start))
  | .fail why => .fail why
  | .hit n stop tr =>
    match scan src stop .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok next =>
      if next.kind = .power ∧ allowsPower ctx.mode first.kind = false
      then .fail (.syntaxError first.span.start)
      else prependReply ⟨keyword :: tr.tokens, ⟨.type_parameter, "expression", pos, stop⟩ :: tr.marks⟩
        (finishTypeParameter ctx front (some n) stop d next.kind)

def typeParamConstraint (src : Source) (ctx : Context) (front : TypeParamLead) (pos d : Nat)
    (keyword : Token) (unary : Nat → Reply Node) : Reply Node :=
  if !ctx.flags.typeProbe && (keyword.flags.fixed || keyword.flags.braced) then
    .fail (.syntaxError keyword.span.start)
  else
    match constraintRoute src ctx keyword.span.stop with
    | .error e => .fail (.lexical e)
    | .ok none => .fail (typePending d)
    | .ok (some first) =>
      typeParamOperand src ctx front pos d keyword first (unary keyword.span.stop)

def typeParamBound (src : Source) (ctx : Context) (front : TypeParamLead) (pos d : Nat)
    (unary : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok keyword =>
    if keyword.kind = .kwExtends then typeParamConstraint src ctx front pos d keyword unary
    else finishTypeParameter ctx front none pos d keyword.kind

theorem typeParamTail_eq {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}
    (front : TypeParamLead) (off : extra .type = false) :
    typeParamTail src ctx (run (incremental extra) src d) front pos =
      typeParamBound src ctx front pos d (run (incremental extra) src d .unary_expression ctx) := by
  simp only [typeParamTail, eval_opt_typeBound off, eval_opt_parameterDefault off,
    typeBoundReply, typeParamBound]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok keyword =>
    by_cases hk : keyword.kind = .kwExtends
    case neg =>
      simp only [ite_eq_right hk, bindReply, parameterDefaultReply, hs, finishTypeParameter]
      by_cases eq : keyword.kind = .equal <;> simp only [eq, ↓reduceIte] <;> rfl
    simp only [ite_eq_left hk, typeParamConstraint]
    split
    · rfl
    cases constraintRoute src ctx keyword.span.stop with
    | error => rfl
    | ok selected =>
      cases selected with
      | none => rfl
      | some first =>
        cases run (incremental extra) src d .unary_expression ctx keyword.span.stop with
        | fail why => cases why <;> rfl
        | hit n stop tr =>
          simp only [typeParamOperand, expressionBoundFinish, constraintOperand]
          cases next : scan src stop .normal ctx.mode with
          | error => rfl
          | ok t =>
            by_cases hp : t.kind = .power ∧ allowsPower ctx.mode first.kind = false
            · simp only [ite_eq_left hp]; rfl
            simp only [ite_eq_right hp, bindReply, parameterDefaultReply, next, finishTypeParameter]
            by_cases eq : t.kind = .equal <;> simp only [eq, ↓reduceIte] <;> rfl

end Spec.TypeScript.Full
