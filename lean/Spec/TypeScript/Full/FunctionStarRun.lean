import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionNameRun

namespace Spec.TypeScript.Full

open Initial

def functionStarReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (generator : Bool) : Reply (Option Node) :=
  if generator then
    bindReply (importToken src ctx pos .star) fun t p =>
      .hit (some (Node.inContext ctx t.span .asteriskToken .nil)) p {}
  else
    bindReply (negativeReply pos (importToken src ctx pos .star)) fun _ p => .hit none p {}

def functionKind (isAsync generator : Bool) : FunctionKind :=
  if isAsync then if generator then .asyncGenerator else .asyncFunction
  else if generator then .generator else .ordinary

def functionLabel (isAsync generator : Bool) : String :=
  if isAsync then if generator then "async_generator" else "async"
  else if generator then "generator" else "ordinary"

def functionRule (expression : Bool) : Rule :=
  if expression then .function_expression else .function_declaration

def functionTagged (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (expression isAsync generator : Bool) (start : Nat) (mods : Option (Items Node))
    (star : Option Node) (anchor : Nat) : Reply Node :=
  markReply (functionRule expression) (functionLabel isAsync generator) pos
    (functionTailReply src ctx anchor d call
      ⟨start, mods, star, functionKind isAsync generator, expression⟩)

def functionStarRead (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (expression isAsync : Bool) (start : Nat) (mods : Option (Items Node)) (p : Nat) : Reply Node :=
  let inner := if expression then ctx.enter .expression else ctx
  match importToken src inner p .star with
  | .fail _ => functionTagged src ctx pos d call expression isAsync false start mods none p
  | .hit t q tr => prependReply tr (functionTagged src ctx pos d call expression isAsync true
      start mods (some (Node.inContext inner t.span .asteriskToken .nil)) q)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool} {r : Rule}

theorem eval_functionStar :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (functionStar kind) =
      functionStarReply src ctx pos kind.isGenerator := by
  rw [functionStar, functionStarReply]
  split
  · simp only [tokenNode, Doc.eval_map, Doc.eval_importMap, eval_importToken (src := src) (k := .star) (by decide),
      bindReply_assoc, bindReply_pure]
  rw [Doc.eval_map, Doc.eval_negative, eval_importToken (src := src) (by decide)]

theorem functionKind_async (a g : Bool) : (functionKind a g).isAsync = a := by
  cases a <;> cases g <;> rfl

theorem functionKind_generator (a g : Bool) : (functionKind a g).isGenerator = g := by
  cases a <;> cases g <;> rfl

theorem functionTailReply_committed (lead : FunctionLead) :
    functionTailReply src ctx pos d call lead ≠ .fail .miss := by
  suffices keep : cutReply pos (functionTailReply src ctx pos d call lead) =
      functionTailReply src ctx pos d call lead by
    intro miss
    rw [miss] at keep
    cases keep
  have nameCut : cutReply pos (functionNameReply src ctx pos call lead) =
      functionNameReply src ctx pos call lead := by
    unfold functionNameReply FunctionLead.nameContext
    cases lead.expression
    · exact cut_declaredFunctionName
    · exact import_cut_opt _
  have finishCut (inner : Context) (p anchor : Nat) (target : FunctionTarget) :
      cutReply pos (functionFinish src inner p d call lead.kind anchor target) =
        functionFinish src inner p d call lead.kind anchor target := by
    cases target <;> simp only [functionFinish, import_cut_bind, import_cut_twice, import_cut_hit,
      cut_functionEndReply]
  simp only [functionTailReply, functionTypes, functionParams, functionReturn,
    import_cut_bind, nameCut, import_cut_opt, import_cut_twice, cut_functionReturn, finishCut]

theorem functionStarRead_committed {expression isAsync : Bool} {start p : Nat}
    {mods : Option (Items Node)} :
    functionStarRead src ctx pos d call expression isAsync start mods p ≠ .fail .miss := by
  have keep (owner : Rule) (label : String) (lead : FunctionLead) (q : Nat) :
      markReply owner label pos (functionTailReply src ctx q d call lead) ≠ .fail .miss := by
    cases h : functionTailReply src ctx q d call lead with
    | fail why => exact fun m => functionTailReply_committed lead (h.trans m)
    | hit => simp [markReply]
  unfold functionStarRead
  dsimp only
  split
  · exact keep _ _ _ _
  rename_i t q tr _
  have through (a : Reply Node) (no : a ≠ .fail .miss) :
      prependReply tr a ≠ .fail .miss := by
    cases a with
    | fail => exact no
    | hit => simp [prependReply]
  exact through _ (keep _ _ _ _)

end Spec.TypeScript.Full
