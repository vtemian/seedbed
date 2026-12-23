import Spec.TypeScript.Full.FunctionFinishRun

namespace Spec.TypeScript.Full

open Initial

def functionReturn (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (anchor : Nat) (build : Option Node → FunctionTarget) : Reply Node :=
  bindReply (accessorReturn src ctx pos call) fun ty p =>
    functionFinish src ctx p d call kind anchor (build ty)

def functionParams (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (anchor : Nat) (build : Delimited → Option Node → FunctionTarget) :
    Reply Node :=
  bindReply (cutReply anchor
    (functionRequired src ctx pos .leftParen (call .parameter_list (ctx.enter (.parameters kind)) pos)))
    fun ps p => functionReturn src ctx p d call kind anchor (build ps)

def functionTypes (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (anchor : Nat) (exported : Bool) (build : FunctionBuilder) :
    Reply Node :=
  bindReply (optReply pos (call .type_parameters ctx pos)) fun ts p =>
    functionParams src (if exported then ctx.enter .exportBody else ctx) p d call kind
      (if exported then p else anchor) (build ts)

variable {src : Source} {ctx : Context} {pos d anchor : Nat} {call : Call Value}
  {kind : FunctionKind} {r : Rule} {extra : Rule → Bool}

theorem eval_incremental_functionSignature
    (build : Delimited → Option Node → Option Node → Nat → Node) :
    bindReply (cutReply anchor (eval (owner := r) src (run (incremental extra) src d) ctx pos
        (functionSignature kind)))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2) q {}) =
    functionParams src ctx pos d (run (incremental extra) src d) kind anchor
      (fun ps ty => .declaration (build ps ty)) := by
  simp only [functionSignature, eval_seq, eval_functionParameters, eval_functionReturn,
    eval_incremental_functionEnd, import_cut_bind, cut_functionReturn, cut_functionEndReply,
    bindReply_assoc, bindReply_pure, import_cut_hit, functionParams, functionReturn, functionFinish]

theorem eval_signatureWithBody
    (build : Option Delimited → Delimited → Option Node → Option Node → Nat → Node) :
    bindReply (cutReply pos (eval (owner := r) src (run (incremental extra) src d) ctx pos
        (signatureWithBody kind)))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) q {}) =
    functionTypes src ctx pos d (run (incremental extra) src d) kind pos false
      (fun ts ps ty => .declaration (build ts ps ty)) := by
  simp only [signatureWithBody, eval_seq, eval_opt, eval_ref, import_cut_bind, import_cut_opt,
    import_cut_hit, bindReply_assoc, bindReply_pure, functionTypes, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext types p
  exact eval_incremental_functionSignature (build types)

theorem eval_declarationSignature :
    eval src call ctx pos (declarationSignature kind) =
      if ctx.flags.declarationExport.isSome then
        cutReply pos (eval (owner := .function_declaration) src call (ctx.enter .exportBody) pos
          (functionSignature kind))
      else eval (owner := .function_declaration) src call ctx pos (functionSignature kind) := by
  rw [declarationSignature, eval_choice, eval, eval, eval, eval]
  cases ctx.flags.declarationExport.isSome with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_cut, eval_within]
    cases eval (owner := .function_declaration) src call (ctx.enter .exportBody) pos
        (functionSignature kind) with
    | fail why => cases why <;> rfl
    | hit => simp [cutReply, choiceReply, Derivation.append]

theorem eval_declarationParams
    (build : Delimited → Option Node → Option Node → Nat → Node) :
    bindReply (cutReply anchor (eval src (run (incremental extra) src d) ctx pos
        (declarationSignature kind)))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2) q {}) =
    functionParams src (if ctx.flags.declarationExport.isSome then ctx.enter .exportBody else ctx)
      pos d (run (incremental extra) src d) kind
      (if ctx.flags.declarationExport.isSome then pos else anchor)
      (fun ps ty => .declaration (build ps ty)) := by
  rw [eval_declarationSignature]
  cases ctx.flags.declarationExport.isSome <;>
    simp only [↓reduceIte, Bool.false_eq_true, import_cut_twice] <;>
    exact eval_incremental_functionSignature build

end Spec.TypeScript.Full
