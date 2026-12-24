import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.FunctionTypeLook

namespace Spec.TypeScript.Full

open Initial

def functionAfterLook (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) (issue : Option Failure) : Reply Node :=
  match issue with
  | none => callableRun src ctx pos pos call .function none {}
  | some why => .fail why

def functionAfterTypes (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) (child : Reply Delimited) : Reply Node :=
  match child with
  | .fail .miss => functionAfterLook src ctx pos call (functionTypeIssue src ctx pos call)
  | .fail why => .fail why
  | .hit ts next first => callableRun src ctx pos next call .function (some ts) first

def functionTypeReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  functionAfterTypes src ctx pos call (call .type_parameters ctx pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_genericFunctionType :
    Doc.eval src.entry src.bytes call ctx pos genericFunctionType =
      match call .type_parameters ctx pos with
      | .fail why => .fail why
      | .hit ts next first => callableRun src ctx pos next call .function (some ts) first := by
  rw [genericFunctionType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, Doc.eval_ref]
  cases call .type_parameters ctx pos with
  | fail => rfl
  | hit ts next first =>
    dsimp only
    rw [Doc.eval_cut, callableRun_eval .function_type]
    simp only [CallableOrigin.anchor, CallableOrigin.afterPrefix, Option.isSome_some]
    cases cutReply next (Doc.eval src.entry src.bytes call ctx next (callableTail (r := .function_type) true)) with
    | fail => rfl
    | hit pair =>
      obtain ⟨_, _⟩ := pair
      rfl

theorem eval_parenthesizedFunctionType :
    Doc.eval src.entry src.bytes call ctx pos parenthesizedFunctionType =
      functionAfterLook src ctx pos call (functionTypeIssue src ctx pos call) := by
  rw [parenthesizedFunctionType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    eval_functionTypeAhead (src := src), functionAfterLook.eq_def]
  cases functionTypeIssue src ctx pos call with
  | some => rfl
  | none =>
    dsimp only
    rw [Doc.eval_cut, callableRun_eval .function_type]
    simp only [CallableOrigin.anchor, CallableOrigin.afterPrefix, Option.isSome_none]
    cases cutReply pos (Doc.eval src.entry src.bytes call ctx pos (callableTail (r := .function_type) false)) with
    | fail => rfl
    | hit pair =>
      obtain ⟨_, _⟩ := pair
      rfl

theorem eval_functionTypeReply :
    Doc.eval src.entry src.bytes call ctx pos functionType = functionTypeReply src ctx pos call := by
  rw [functionType, Doc.eval_choice, eval_genericFunctionType (src := src), eval_parenthesizedFunctionType (src := src),
    functionTypeReply, functionAfterTypes.eq_def]
  cases call .type_parameters ctx pos with
  | fail why => cases why <;> rfl
  | hit => exact callable_choice callableRun_committed

theorem run_incremental_function_type (d : Nat) (on : extra .function_type = true) :
    Read.run (incremental extra) src (d + 1) .function_type ctx pos =
      functionTypeReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := functionType) on rfl (by decide), Read.eval]
  exact eval_functionTypeReply (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
