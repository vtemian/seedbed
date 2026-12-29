import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArgumentsRun
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

abbrev parameterListReply := enclosedReply .parameters
abbrev typeParameterListReply := enclosedReply .typeParameters

theorem eval_parameterList_ordinary (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos parameterList =
      parameterListReply src ctx pos (call .parameter ctx) := by
  rw [parameterList, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_choice, probeParameterList_strict strict]
  have eq := eval_enclosed (src := src) (call := call) (ctx := ctx) (pos := pos)
    .parameters (.ref .parameter)
  simp only [Doc.eval_ref] at eq
  exact eq

theorem run_incremental_parameter_list_ordinary (d : Nat) (on : extra .parameter_list = true)
    (strict : ctx.flags.typeProbe = false) :
    Read.run (incremental extra) src (d + 1) .parameter_list ctx pos =
      parameterListReply src ctx pos (Read.run (incremental extra) src d .parameter ctx) := by
  rw [Read.incremental_step (body := parameterList) on rfl (by decide), Read.eval]
  exact eval_parameterList_ordinary (src := src) (call := Read.run (incremental extra) src d) strict

theorem eval_typeParameters :
    Doc.eval src.entry src.bytes call ctx pos typeParameters =
      typeParameterListReply src ctx pos (call .type_parameter ctx) := by
  rw [typeParameters, Doc.eval_tag, ite_eq_left (by rfl)]
  have eq := eval_enclosed (src := src) (call := call) (ctx := ctx) (pos := pos)
    .typeParameters (.ref .type_parameter)
  simp only [Doc.eval_ref] at eq
  exact eq

theorem run_incremental_type_parameters (d : Nat) (on : extra .type_parameters = true) :
    Read.run (incremental extra) src (d + 1) .type_parameters ctx pos =
      if src.language.typed then
        typeParameterListReply src ctx pos (Read.run (incremental extra) src d .type_parameter ctx)
      else .fail .miss := by
  rw [Read.incremental_angle (body := typeParameters) on rfl rfl]
  split
  case isFalse => rfl
  exact eval_typeParameters (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
