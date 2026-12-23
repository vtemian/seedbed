import Spec.TypeScript.Full.ArgumentsRun
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

abbrev parameterListReply := enclosedReply .parameters
abbrev typeParameterListReply := enclosedReply .typeParameters

theorem eval_parameterList_ordinary (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos parameterList =
      parameterListReply src ctx pos (call .parameter ctx) := by
  rw [parameterList, eval_tag, ite_eq_left (by rfl), eval_choice, probeParameterList_strict strict]
  have eq := eval_enclosed (src := src) (call := call) (ctx := ctx) (pos := pos)
    .parameters (.ref .parameter)
  simp only [eval_ref] at eq
  exact eq

theorem run_incremental_parameter_list_ordinary (d : Nat) (on : extra .parameter_list = true)
    (strict : ctx.flags.typeProbe = false) :
    run (incremental extra) src (d + 1) .parameter_list ctx pos =
      parameterListReply src ctx pos (run (incremental extra) src d .parameter ctx) := by
  rw [run, incremental_step (body := parameterList) on rfl]
  exact eval_parameterList_ordinary (call := run (incremental extra) src d) strict

theorem eval_typeParameters :
    eval src call ctx pos typeParameters =
      typeParameterListReply src ctx pos (call .type_parameter ctx) := by
  rw [typeParameters, eval_tag, ite_eq_left (by rfl)]
  have eq := eval_enclosed (src := src) (call := call) (ctx := ctx) (pos := pos)
    .typeParameters (.ref .type_parameter)
  simp only [eval_ref] at eq
  exact eq

theorem run_incremental_type_parameters (d : Nat) (on : extra .type_parameters = true) :
    run (incremental extra) src (d + 1) .type_parameters ctx pos =
      typeParameterListReply src ctx pos (run (incremental extra) src d .type_parameter ctx) := by
  rw [run, incremental_step (body := typeParameters) on rfl]
  exact eval_typeParameters (call := run (incremental extra) src d)

end Spec.TypeScript.Full
