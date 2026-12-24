import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.ConstraintExpressionRun
import Spec.TypeScript.Full.ParameterDefaultRun
import Spec.TypeScript.Full.TypeKeywordEval

namespace Spec.TypeScript.Full

open Initial

def typeBoundReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option (Sum Node Node)) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok keyword =>
    if keyword.kind = .kwExtends then
      if !ctx.flags.typeProbe && (keyword.flags.fixed || keyword.flags.braced) then
        .fail (.syntaxError keyword.span.start)
      else
        match constraintRoute src ctx keyword.span.stop with
        | .error e => .fail (.lexical e)
        | .ok none => typeParamToken (fun n => some (.inl n)) "constrained" pos keyword
            (call .type ctx keyword.span.stop)
        | .ok (some first) =>
          expressionBoundFinish src ctx pos keyword first (call .unary_expression ctx keyword.span.stop)
    else .hit none pos {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {keyword : Token}

private theorem bound_closed {why : Failure}
    (hk : Doc.eval src.entry src.bytes call ctx pos (typeKeyword (r := .type_parameter) .kwExtends) = .fail why) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeBound) = optReply pos (.fail why) := by
  have he : Doc.eval src.entry src.bytes call ctx pos expressionConstraint = .fail why := by
    rw [expressionConstraint, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
    rfl
  have hp : Doc.eval src.entry src.bytes call ctx pos parameterConstraint = .fail why := by
    rw [parameterConstraint, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
    rfl
  rw [Doc.eval_opt, typeBound, Doc.eval_choice, Doc.eval_map, Doc.eval_map, he, hp]
  cases why <;> rfl

private theorem route_type (route : constraintRoute src ctx pos = .ok none) :
    Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := .type_parameter)) = .hit () pos {} ∨
      (Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := .type_parameter)) = .fail .miss ∧
        Doc.eval src.entry src.bytes call ctx pos (expressionStart (r := .type_parameter)) = .fail .miss) := by
  unfold constraintRoute at route
  split at route
  next e hs =>
    rw [typeAhead_error hs]
    split at route
    next h => exact .inl (ite_eq_left h)
    · contradiction
  next t hs =>
    rw [typeAhead_result hs, expressionStart_result hs]
    split at route
    next h => exact .inl (ite_eq_left h)
    next h =>
      split at route
      · cases route
      next he => exact .inr ⟨ite_eq_right h, ite_eq_right he⟩

private theorem bound_type
    (hk : Doc.eval src.entry src.bytes call ctx pos
      (typeKeyword (r := .type_parameter) .kwExtends) =
        .hit keyword keyword.span.stop {tokens := [keyword]})
    (route : constraintRoute src ctx keyword.span.stop = .ok none) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeBound) =
      typeParamToken (fun n => some (.inl n)) "constrained" pos keyword
        (call .type ctx keyword.span.stop) := by
  have choice := route_type (call := call) route
  have he : Doc.eval src.entry src.bytes call ctx pos expressionConstraint = .fail .miss := by
    rw [expressionConstraint, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
    dsimp only
    rw [Doc.eval, Doc.eval_negative]
    rcases choice with yes | ⟨no, miss⟩
    · rw [yes]; rfl
    · rw [no]
      dsimp only [negativeReply]
      rw [Doc.eval, miss]
      rfl
  have hp : Doc.eval src.entry src.bytes call ctx pos parameterConstraint =
      typeParamToken id "constrained" pos keyword (call .type ctx keyword.span.stop) := by
    have gate : Doc.eval (owner := .type_parameter) src.entry src.bytes call ctx
        keyword.span.stop (.choice typeAhead (.negative expressionStart)) =
        .hit () keyword.span.stop {} := by
      rw [Doc.eval_choice, Doc.eval_negative]
      rcases choice with yes | ⟨no, miss⟩
      · rw [yes]; rfl
      · rw [no, miss]; rfl
    rw [parameterConstraint, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
    dsimp only
    rw [Doc.eval_cut, Doc.eval, gate]
    dsimp only
    rw [Doc.eval_ref]
    cases call .type ctx keyword.span.stop with
    | fail why => cases why <;> rfl
    | hit => rfl
  rw [Doc.eval_opt, typeBound, Doc.eval_choice, Doc.eval, he]
  dsimp only [choiceReply]
  rw [Doc.eval, hp]
  cases call .type ctx keyword.span.stop with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem bound_lexical {e : Diagnostic}
    (hk : Doc.eval src.entry src.bytes call ctx pos (typeKeyword (r := .type_parameter) .kwExtends) =
      .hit keyword keyword.span.stop {tokens := [keyword]})
    (route : constraintRoute src ctx keyword.span.stop = .error e) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeBound) = .fail (.lexical e) := by
  have he : Doc.eval src.entry src.bytes call ctx pos expressionConstraint = .fail (.lexical e) := by
    rw [expressionConstraint, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
    dsimp only
    rw [Doc.eval, Doc.eval_negative]
    unfold constraintRoute at route
    split at route
    next err hs =>
      split at route
      · contradiction
      next no =>
        cases route
        rw [typeAhead_error hs, ite_eq_right no]
        dsimp only [negativeReply]
        rw [Doc.eval, expressionStart, Doc.eval, Doc.eval, Doc.eval, Doc.eval, hs]
        rfl
    · split at route
      · contradiction
      split at route <;> contradiction
  rw [Doc.eval_opt, typeBound, Doc.eval_choice, Doc.eval_map, he]
  rfl

theorem eval_opt_typeBound :
    Doc.eval src.entry src.bytes call ctx pos (opt typeBound) =
      typeBoundReply src ctx pos call := by
  have hk := Read.eval_typeKeyword (src := src) (r := .type_parameter) (src := src)
    (call := call) (ctx := ctx) (pos := pos) .kwExtends (by decide)
  rw [typeBoundReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e =>
    rw [hs] at hk
    exact bound_closed (why := .lexical e) hk
  | ok keyword =>
    rw [hs] at hk
    by_cases ext : keyword.kind = .kwExtends
    case neg =>
      simp only [ite_eq_right ext] at hk ⊢
      exact bound_closed hk
    simp only [ite_eq_left ext] at hk ⊢
    cases esc : (!ctx.flags.typeProbe && (keyword.flags.fixed || keyword.flags.braced)) with
    | true =>
      rw [esc] at hk
      exact bound_closed (why := .syntaxError keyword.span.start) hk
    | false =>
      simp only [esc, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      cases route : constraintRoute src ctx keyword.span.stop with
      | error => exact bound_lexical hk route
      | ok selected =>
        cases selected with
        | none => exact bound_type hk route
        | some => exact eval_expressionBound (src := src) hk route

end Spec.TypeScript.Full
