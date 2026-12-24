import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ObjectHeadRun

namespace Spec.TypeScript.Full

open Initial

def accessorTarget (getter : Bool) : Rule := if getter then .get_accessor else .set_accessor

def accessorLabel (getter : Bool) : String := if getter then "getter" else "setter"

def valueAccessorName (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (getter : Bool) (mods : Option (Items Node)) (kw : Token) : Reply Node :=
  bindReply (cutReply pos (call .property_name ctx pos)) fun key q =>
    functionTypes src ctx q d call .ordinary pos false
      (fun ts ps ty => .declaration (Node.valueAccessor ctx getter mods kw key ts ps ty))

def valueAccessorTail (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (getter : Bool) (mods : Option (Items Node)) : Reply Node :=
  bindReply (accessorLeadReply src ctx pos getter) fun kw p =>
    valueAccessorName src ctx p d call getter mods kw

def valueAccessorReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (getter : Bool) : Reply Node :=
  markReply (accessorTarget getter) (accessorLabel getter) pos
    (bindReply (memberMods src ctx pos d extra) fun mods p =>
      valueAccessorTail src ctx p d (Read.run (incremental extra) src d) getter mods)

variable {src : Read.Input} {ctx : Context} {pos start d : Nat} {r : Rule} {extra : Rule → Bool}
  {call : Call Value}

theorem eval_anchoredSignature (kind : FunctionKind)
    (build : Option Delimited → Delimited → Option Node → Option Node → Nat → Node) :
    bindReply (cutReply start (Doc.eval (owner := r) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
        (signatureWithBody kind)))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) q {}) =
    functionTypes src ctx pos d (Read.run (incremental extra) src d) kind start false
      (fun ts ps ty => .declaration (build ts ps ty)) := by
  simp only [signatureWithBody, Doc.eval_seq, Doc.eval_opt, Doc.eval_ref, import_cut_bind, import_cut_opt,
    import_cut_hit, bindReply_assoc, bindReply_pure, functionTypes, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext types p
  exact eval_incremental_functionSignature (src := src) (build types)

private theorem eval_valueAccessor (label : Alternative r) (getter : Bool)
    (active : enabled r label ctx = true)
    (owner : r = accessorTarget getter) (labelled : label.val = accessorLabel getter) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (valueAccessor label getter) =
      valueAccessorReply src ctx pos d extra getter := by
  rw [valueAccessor, Doc.eval_tag, ite_eq_left active]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_memberModifiers (src := src), eval_accessorLead (src := src), Doc.eval_cut, Doc.eval_ref,
    import_cut_bind, import_cut_hit, bindReply_assoc, bindReply_pure,
    valueAccessorReply, valueAccessorTail, valueAccessorName, labelled, owner]
  congr 1
  congr 1
  funext mods p
  congr 1
  funext kw q
  congr 1
  funext key v
  exact eval_anchoredSignature (src := src) .ordinary (Node.valueAccessor ctx getter mods kw key)

theorem run_incremental_get_accessor (d : Nat) (on : extra .get_accessor = true) :
    Read.run (incremental extra) src (d + 1) .get_accessor ctx pos =
      valueAccessorReply src ctx pos d extra true := by
  rw [Read.incremental_step (body := getAccessor) on rfl (by decide), Read.eval]
  exact eval_valueAccessor (src := src) (r := .get_accessor) ⟨"getter", by decide⟩ true rfl rfl rfl

theorem run_incremental_set_accessor (d : Nat) (on : extra .set_accessor = true) :
    Read.run (incremental extra) src (d + 1) .set_accessor ctx pos =
      valueAccessorReply src ctx pos d extra false := by
  rw [Read.incremental_step (body := setAccessor) on rfl (by decide), Read.eval]
  exact eval_valueAccessor (src := src) (r := .set_accessor) ⟨"setter", by decide⟩ false rfl rfl rfl

end Spec.TypeScript.Full
