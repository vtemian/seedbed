import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.TypeParameterRun
import Spec.TypeScript.Full.TypeBoundRun

namespace Spec.TypeScript.Full

open Initial

def finishTypeParameter (ctx : Context) (front : TypeParamLead) (bound : Option (Sum Node Node))
    (stop : Nat) (next : Token) (read : Nat → Reply Node) : Reply Node :=
  if next.kind = .equal then
    typeParamTyped "default" stop next (read next.span.stop) (fun fallback last =>
      .hit (Node.typeParam ctx front.modifiers front.ident bound (some fallback) last) last {})
  else .hit (Node.typeParam ctx front.modifiers front.ident bound none stop) stop {}

def typeParamAfterBound (src : Read.Input) (ctx : Context) (front : TypeParamLead)
    (read : Nat → Reply Node) (bound : Option (Sum Node Node)) (stop : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
  | .error e => .fail (.lexical e)
  | .ok next => finishTypeParameter ctx front bound stop next read

def typeParamOperand (src : Read.Input) (ctx : Context) (front : TypeParamLead) (pos : Nat)
    (keyword first : Token) (read : Nat → Reply Node) (child : Reply Node) : Reply Node :=
  match child with
  | .fail .miss => .fail (.syntaxError (if first.kind == .eof then keyword.span.stop else first.span.start))
  | .fail why => .fail why
  | .hit n stop tr =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | .error e => .fail (.lexical e)
    | .ok next =>
      if next.kind = .power ∧ allowsPower ctx.mode first.kind = false
      then .fail (.syntaxError first.span.start)
      else prependReply (typeParamTrace "expression" pos keyword stop tr)
        (finishTypeParameter ctx front (some (.inr n)) stop next read)

def typeParamConstraint (src : Read.Input) (ctx : Context) (front : TypeParamLead) (pos : Nat)
    (keyword : Token) (call : Call Value) : Reply Node :=
  if !ctx.flags.typeProbe && (keyword.flags.fixed || keyword.flags.braced) then
    .fail (.syntaxError keyword.span.start)
  else
    match constraintRoute src ctx keyword.span.stop with
    | .error e => .fail (.lexical e)
    | .ok none =>
      typeParamTyped "constrained" pos keyword (call .type ctx keyword.span.stop)
        (fun n => typeParamAfterBound src ctx front (call .type ctx) (some (.inl n)))
    | .ok (some first) =>
      typeParamOperand src ctx front pos keyword first (call .type ctx)
        (call .unary_expression ctx keyword.span.stop)

def typeParamBound (src : Read.Input) (ctx : Context) (front : TypeParamLead) (pos : Nat)
    (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok keyword =>
    if keyword.kind = .kwExtends then typeParamConstraint src ctx front pos keyword call
    else finishTypeParameter ctx front none pos keyword (call .type ctx)

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value}

private theorem default_tail (front : TypeParamLead) (read : Nat → Reply Node)
    (bound : Option (Sum Node Node)) (p : Nat) :
    bindReply (parameterDefaultReply src ctx p read) (fun fallback stop =>
      .hit (Node.typeParam ctx front.modifiers front.ident bound fallback stop) stop {}) =
      typeParamAfterBound src ctx front read bound p := by
  rw [parameterDefaultReply, typeParamAfterBound]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | error => rfl
  | ok t =>
    by_cases eq : t.kind = .equal
    · simp only [finishTypeParameter, ite_eq_left eq, bind_typeParamToken]
    · simp only [finishTypeParameter, ite_eq_right eq]; rfl

private theorem hit_tail {α : Type} (x : α) (p : Nat) (tr : Derivation)
    (next : α → Nat → Reply Node) :
    bindReply (.hit x p tr) next = prependReply tr (next x p) := by
  cases h : next x p <;> simp [bindReply, h, prependReply]

theorem typeParamTail_eq (front : TypeParamLead) :
    typeParamTail src ctx call front pos = typeParamBound src ctx front pos call := by
  simp only [typeParamTail, eval_opt_typeBound (src := src), eval_opt_parameterDefault (src := src), default_tail,
    typeBoundReply, typeParamBound]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok keyword =>
    by_cases hk : keyword.kind = .kwExtends
    case neg =>
      simp only [ite_eq_right hk, bindReply_pure, typeParamAfterBound, hs]
    simp only [ite_eq_left hk, typeParamConstraint]
    split
    · rfl
    cases constraintRoute src ctx keyword.span.stop with
    | error => rfl
    | ok selected =>
      cases selected with
      | none => simp only [bind_typeParamToken]
      | some first =>
        cases call .unary_expression ctx keyword.span.stop with
        | fail why => cases why <;> rfl
        | hit n stop tr =>
          simp only [typeParamOperand, expressionBoundFinish, constraintOperand]
          cases next : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
          | error => rfl
          | ok t =>
            by_cases hp : t.kind = .power ∧ allowsPower ctx.mode first.kind = false
            · simp only [ite_eq_left hp]; rfl
            simp only [ite_eq_right hp, hit_tail, typeParamAfterBound, next, typeParamTrace]

end Spec.TypeScript.Full
