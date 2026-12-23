import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.FunctionTypeLook

namespace Spec.TypeScript.Full

open Initial

def functionAfterLook (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) (issue : Option Failure) : Reply Node :=
  match issue with
  | none => callableRun src ctx pos pos call .function none {}
  | some why => .fail why

def functionAfterTypes (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) (child : Reply Delimited) : Reply Node :=
  match child with
  | .fail .miss => functionAfterLook src ctx pos call (functionTypeIssue src ctx pos call)
  | .fail why => .fail why
  | .hit ts next first => callableRun src ctx pos next call .function (some ts) first

def functionTypeReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  functionAfterTypes src ctx pos call (call .type_parameters ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_genericFunctionType :
    eval src call ctx pos genericFunctionType =
      match call .type_parameters ctx pos with
      | .fail why => .fail why
      | .hit ts next first => callableRun src ctx pos next call .function (some ts) first := by
  rw [genericFunctionType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, eval_ref]
  cases call .type_parameters ctx pos with
  | fail => rfl
  | hit ts next first =>
    dsimp only
    rw [eval_cut, callableRun_eval .function_type]
    simp only [CallableOrigin.anchor, CallableOrigin.afterPrefix, Option.isSome_some]
    cases cutReply next (eval src call ctx next (callableTail (r := .function_type) true)) with
    | fail => rfl
    | hit pair =>
      obtain ⟨_, _⟩ := pair
      rfl

theorem eval_parenthesizedFunctionType :
    eval src call ctx pos parenthesizedFunctionType =
      functionAfterLook src ctx pos call (functionTypeIssue src ctx pos call) := by
  rw [parenthesizedFunctionType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    eval_functionTypeAhead, functionAfterLook.eq_def]
  cases functionTypeIssue src ctx pos call with
  | some => rfl
  | none =>
    dsimp only
    rw [eval_cut, callableRun_eval .function_type]
    simp only [CallableOrigin.anchor, CallableOrigin.afterPrefix, Option.isSome_none]
    cases cutReply pos (eval src call ctx pos (callableTail (r := .function_type) false)) with
    | fail => rfl
    | hit pair =>
      obtain ⟨_, _⟩ := pair
      rfl

theorem eval_functionTypeReply :
    eval src call ctx pos functionType = functionTypeReply src ctx pos call := by
  rw [functionType, eval_choice, eval_genericFunctionType, eval_parenthesizedFunctionType,
    functionTypeReply, functionAfterTypes.eq_def]
  cases call .type_parameters ctx pos with
  | fail why => cases why <;> rfl
  | hit => exact callable_choice callableRun_committed

theorem run_incremental_function_type (d : Nat) (on : extra .function_type = true) :
    run (incremental extra) src (d + 1) .function_type ctx pos =
      functionTypeReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := functionType) on rfl]
  exact eval_functionTypeReply (call := run (incremental extra) src d)

end Spec.TypeScript.Full
