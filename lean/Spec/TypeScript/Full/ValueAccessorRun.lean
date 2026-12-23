import Spec.TypeScript.Full.ObjectHeadRun

namespace Spec.TypeScript.Full

open Initial

def accessorTarget (getter : Bool) : Rule := if getter then .get_accessor else .set_accessor

def accessorLabel (getter : Bool) : String := if getter then "getter" else "setter"

def valueAccessorName (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (getter : Bool) (mods : Option (Items Node)) (kw : Token) : Reply Node :=
  bindReply (cutReply pos (call .property_name ctx pos)) fun key q =>
    functionTypes src ctx q d call .ordinary pos false
      (fun ts ps ty => .declaration (Node.valueAccessor ctx getter mods kw key ts ps ty))

def valueAccessorTail (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (getter : Bool) (mods : Option (Items Node)) : Reply Node :=
  bindReply (accessorLeadReply src ctx pos getter) fun kw p =>
    valueAccessorName src ctx p d call getter mods kw

def valueAccessorReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (getter : Bool) : Reply Node :=
  markReply (accessorTarget getter) (accessorLabel getter) pos
    (bindReply (memberMods src ctx pos d extra) fun mods p =>
      valueAccessorTail src ctx p d (run (incremental extra) src d) getter mods)

variable {src : Source} {ctx : Context} {pos start d : Nat} {r : Rule} {extra : Rule → Bool}
  {call : Call Value}

theorem eval_anchoredSignature (kind : FunctionKind)
    (build : Option Delimited → Delimited → Option Node → Option Node → Nat → Node) :
    bindReply (cutReply start (eval (owner := r) src (run (incremental extra) src d) ctx pos
        (signatureWithBody kind)))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) q {}) =
    functionTypes src ctx pos d (run (incremental extra) src d) kind start false
      (fun ts ps ty => .declaration (build ts ps ty)) := by
  simp only [signatureWithBody, eval_seq, eval_opt, eval_ref, import_cut_bind, import_cut_opt,
    import_cut_hit, bindReply_assoc, bindReply_pure, functionTypes, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext types p
  exact eval_incremental_functionSignature (build types)

private theorem eval_valueAccessor (label : Alternative r) (getter : Bool)
    (active : enabled r label ctx = true)
    (owner : r = accessorTarget getter) (labelled : label.val = accessorLabel getter) :
    eval src (run (incremental extra) src d) ctx pos (valueAccessor label getter) =
      valueAccessorReply src ctx pos d extra getter := by
  rw [valueAccessor, eval_tag, ite_eq_left active]
  simp only [eval_importMap, eval_seq, eval_memberModifiers, eval_accessorLead, eval_cut, eval_ref,
    import_cut_bind, import_cut_hit, bindReply_assoc, bindReply_pure,
    valueAccessorReply, valueAccessorTail, valueAccessorName, labelled, owner]
  congr 1
  congr 1
  funext mods p
  congr 1
  funext kw q
  congr 1
  funext key v
  exact eval_anchoredSignature .ordinary (Node.valueAccessor ctx getter mods kw key)

theorem run_incremental_get_accessor (d : Nat) (on : extra .get_accessor = true) :
    run (incremental extra) src (d + 1) .get_accessor ctx pos =
      valueAccessorReply src ctx pos d extra true := by
  rw [run, incremental_step (body := getAccessor) on rfl]
  exact eval_valueAccessor (r := .get_accessor) ⟨"getter", by decide⟩ true rfl rfl rfl

theorem run_incremental_set_accessor (d : Nat) (on : extra .set_accessor = true) :
    run (incremental extra) src (d + 1) .set_accessor ctx pos =
      valueAccessorReply src ctx pos d extra false := by
  rw [run, incremental_step (body := setAccessor) on rfl]
  exact eval_valueAccessor (r := .set_accessor) ⟨"setter", by decide⟩ false rfl rfl rfl

end Spec.TypeScript.Full
