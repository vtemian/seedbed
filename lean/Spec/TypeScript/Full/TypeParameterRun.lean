import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeParameterModifiersRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

structure TypeParamLead where
  modifiers : Option (Items Node)
  ident : Node

def typeParamLead (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply TypeParamLead :=
  bindReply (typeModifiersReply src ctx pos d) (fun mods p =>
    bindReply (markReply .type_parameter "plain" p (Read.run grammar src d .identifier_reference ctx p))
      (fun ident q => .hit ⟨mods, ident⟩ q {}))

def typeParamTail (src : Read.Input) (ctx : Context) (call : Call Value) (front : TypeParamLead)
    (pos : Nat) : Reply Node :=
  bindReply (Doc.eval src.entry src.bytes call ctx pos (opt typeBound)) (fun bound p =>
    bindReply (Doc.eval src.entry src.bytes call ctx p (opt parameterDefault)) (fun fallback stop =>
      .hit (Node.typeParam ctx front.modifiers front.ident bound fallback stop) stop {}))

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_type_parameter (d : Nat) (on : extra .type_parameter = true) :
    Read.run (incremental extra) src (d + 1) .type_parameter ctx pos =
      bindReply (typeParamLead src ctx pos d)
        (typeParamTail src ctx (Read.run (incremental extra) src d)) := by
  rw [Read.incremental_step (body := typeParameter) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeParameter = _
  have named (p : Nat) :
      Read.run (incremental extra) src d .identifier_reference ctx p =
        Read.run grammar src d .identifier_reference ctx p := by
    rw [Read.incremental_available rfl]
    rfl
  have current : Doc.eval (owner := .type_parameter) src.entry src.bytes (Read.run (incremental extra) src d)
      ctx pos .context = .hit ctx pos {} := by rw [Doc.eval]
  simp only [typeParameter, Form.mapWithContext, Doc.eval_map, Doc.eval_seq, current,
    eval_typeModifiers (src := src), Doc.eval_tag,
    ite_eq_left (show enabled .type_parameter ⟨"plain", by decide⟩ ctx = true from rfl),
    Doc.eval_ref, named, Doc.eval_here, typeParamLead, bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
