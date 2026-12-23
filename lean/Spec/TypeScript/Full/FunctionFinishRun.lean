import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.AccessorTailRun
import Spec.TypeScript.Full.SignatureReturnRun
import Spec.TypeScript.Full.FunctionBodyEval

namespace Spec.TypeScript.Full

open Initial

inductive FunctionTarget where
  | expression (build : Node → Node)
  | declaration (build : Option Node → Nat → Node)

abbrev FunctionBuilder := Option Delimited → Delimited → Option Node → FunctionTarget

def functionRequired (src : Source) (ctx : Context) (pos : Nat)
    (key : TokenKind) {α : Type} (reply : Reply α) : Reply α :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = key then reply else .fail (.syntaxError t.span.start)

def functionEndReply (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) : Reply (Option Node × Nat) :=
  match call .function_body (ctx.enter (.functionBody kind)) pos with
  | .hit body p tr => .hit (some body, body.span.stop) p tr
  | .fail .miss => bindReply (checkedStopReply src ctx pos d) fun stop q => .hit (none, stop) q {}
  | .fail why => .fail why

def functionFinish (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (anchor : Nat) : FunctionTarget → Reply Node
  | .expression build =>
    bindReply (cutReply anchor (functionRequired src ctx pos .leftBrace
      (call .function_body (ctx.enter (.functionBody kind)) pos)))
      fun body q => .hit (build body) q {}
  | .declaration build =>
    bindReply (functionEndReply src ctx pos d call kind) fun pair q =>
      .hit (build pair.1 pair.2) q {}

variable {src : Source} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {r : Rule} {extra : Rule → Bool}

theorem eval_functionRequired {α : Type} (key : TokenKind) (scope : Scope) (a : Body r α) :
    eval src call ctx pos (.map Prod.snd (.seq (signatureDelimiter key) (.within scope a))) =
      functionRequired src ctx pos key (eval src call (ctx.enter scope) pos a) := by
  rw [eval, eval, signatureDelimiter, eval, eval, functionRequired]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = key
    · simp only [beq_iff_eq, ite_eq_left h, eval_within]
      cases eval src call (ctx.enter scope) pos a <;> simp [Derivation.append]
    simp [h]

theorem eval_functionParameters :
    eval (owner := r) src call ctx pos (functionParameters kind) =
      functionRequired src ctx pos .leftParen (call .parameter_list (ctx.enter (.parameters kind)) pos) :=
  eval_functionRequired (r := r) .leftParen (.parameters kind) (.ref .parameter_list)

theorem eval_incremental_functionEnd :
    eval (owner := r) src (run (incremental extra) src d) ctx pos (functionEnd kind) =
      functionEndReply src ctx pos d (run (incremental extra) src d) kind := by
  rw [functionEnd, eval_choice, eval_map, eval_within, eval_ref, eval_map,
    eval_incremental_checkedStop, functionEndReply]
  cases run (incremental extra) src d .function_body (ctx.enter (.functionBody kind)) pos with
  | fail why => cases why <;> rfl
  | hit => simp [bindReply, choiceReply, Derivation.append]

theorem functionEndReply_committed :
    functionEndReply src ctx pos d call kind ≠ .fail .miss := by
  rw [functionEndReply]
  cases call .function_body (ctx.enter (.functionBody kind)) pos with
  | hit => simp
  | fail why =>
    cases why <;> first | (intro h; cases h) | skip
    cases t : checkedStopReply src ctx pos d with
    | fail e => cases e <;> first | exact False.elim (checkedStopReply_committed t) | simp [bindReply]
    | hit => simp [bindReply]

theorem cut_functionEndReply {p : Nat} :
    cutReply p (functionEndReply src ctx pos d call kind) =
      functionEndReply src ctx pos d call kind := import_cut_stable _ _ functionEndReply_committed

theorem eval_functionReturn :
    eval (owner := r) src call ctx pos (opt (returnAfter .colon)) =
      accessorReturn src ctx pos call := by
  rw [eval_opt, returnAfter_result]
  rfl

theorem cut_functionReturn {anchor : Nat} :
    cutReply anchor (accessorReturn src ctx pos call) = accessorReturn src ctx pos call :=
  import_cut_opt _

end Spec.TypeScript.Full
