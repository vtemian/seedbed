import Spec.TypeScript.Full.TypeParameterModifiersRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

structure TypeParamLead where
  modifiers : Option (Items Node)
  ident : Node

def typeParamLead (src : Source) (ctx : Context) (pos d : Nat) : Reply TypeParamLead :=
  bindReply (typeModifiersReply src ctx pos d) (fun mods p =>
    bindReply (markReply .type_parameter "plain" p (run grammar src d .identifier_reference ctx p))
      (fun ident q => .hit ⟨mods, ident⟩ q {}))

def typeParamTail (src : Source) (ctx : Context) (call : Call Value) (front : TypeParamLead)
    (pos : Nat) : Reply Node :=
  bindReply (eval src call ctx pos (opt typeBound)) (fun bound p =>
    bindReply (eval src call ctx p (opt parameterDefault)) (fun fallback stop =>
      .hit (Node.typeParam ctx front.modifiers front.ident bound fallback stop) stop {}))

variable {src : Source} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_type_parameter (d : Nat) (on : extra .type_parameter = true) :
    run (incremental extra) src (d + 1) .type_parameter ctx pos =
      bindReply (typeParamLead src ctx pos d)
        (typeParamTail src ctx (run (incremental extra) src d)) := by
  rw [run, incremental_step (body := typeParameter) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeParameter = _
  have named (p : Nat) :
      run (incremental extra) src d .identifier_reference ctx p =
        run grammar src d .identifier_reference ctx p := by
    rw [run, incremental_available rfl]
    rfl
  have current : eval (owner := .type_parameter) src (run (incremental extra) src d)
      ctx pos .context = .hit ctx pos {} := by rw [eval]
  simp only [typeParameter, Form.mapWithContext, eval_map, eval_seq, current,
    eval_typeModifiers, eval_tag,
    ite_eq_left (show enabled .type_parameter ⟨"plain", by decide⟩ ctx = true from rfl),
    eval_ref, named, eval_here, typeParamLead, bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
