import Spec.TypeScript.Full.ModuleStopRun
import Spec.TypeScript.Full.ModifierFollow
import Spec.TypeScript.Full.ExportAssignmentEval

namespace Spec.TypeScript.Full

open Initial

def exportMarker (src : Source) (ctx : Context) (pos : Nat) (equals : Bool) : Reply Token :=
  if equals then importToken src ctx pos .equal
  else bindReply (importWord src ctx pos .kwDefault) fun kw p =>
    if defaultAhead src p ctx.mode then .fail .miss else .hit kw p {}

def exportValueNode (ctx : Context) (start : Nat) (equals : Bool) (expr : Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .exportAssignment
    (.optionalMany none (.flag equals (.child expr .nil)))

def exportValueOperand (src : Source) (ctx : Context) (start pos d : Nat) (equals : Bool)
    (child : Reply Node) : Reply Node :=
  let c := ctx.enter .exportBody
  bindReply (recoverExpression src (c.enter .freshAssignment) pos child) fun expr p =>
    moduleFinish src c p d (exportValueNode ctx start equals expr)

def exportValueTail (src : Source) (ctx : Context) (start pos d : Nat) (equals : Bool)
    (call : Call Value) : Reply Node :=
  let c := ctx.enter .exportBody
  bindReply (exportMarker src c pos equals) fun _ p =>
    exportValueOperand src ctx start p d equals
      (call .assignment_expression (c.enter .freshAssignment) p)

def exportValueReply (src : Source) (ctx : Context) (pos d : Nat) (equals : Bool)
    (call : Call Value) : Reply Node :=
  markReply (if equals then .export_assignment else .export_default)
    (if equals then "equals" else "expression") pos
    (bindReply (importWord src ctx pos .kwExport) fun kw p =>
      exportValueTail src ctx kw.span.start p d equals call)

private def followWord {r : Rule} (test : Token → Bool) : Body r Unit :=
  .map (fun _ => ()) (.guard (fun _ t => test t) (.peek .normal))

private def defaultLead {r : Rule} : Body r Unit :=
  .choice (followWord (fun t => isDefaultTarget t.kind))
    (.choice (.map Prod.snd (.seq (tok .kwAbstract)
      (followWord (fun t => !t.precedingLineBreak && t.kind == .kwClass))))
      (.map Prod.snd (.seq (tok .kwAsync)
        (followWord (fun t => !t.precedingLineBreak && t.kind == .kwFunction)))))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {r : Rule}
  {extra : Rule → Bool}

theorem negative_defaultFollow :
    eval (owner := r) src call ctx pos (.negative defaultFollow) =
      if defaultAhead src pos ctx.mode then .fail .miss else .hit () pos {} := by
  have same : eval (owner := r) src call ctx pos defaultFollow =
      eval (owner := .modifier) src call ctx pos (modifierFollow .kwDefault) := by
    change eval (owner := r) src call ctx pos defaultLead =
      eval (owner := .modifier) src call ctx pos defaultLead
    simp only [defaultLead, followWord, tok, eval]
  have yes := eval_modifierFollow (src := src) (call := call) (ctx := ctx) (pos := pos) .kwDefault
  rw [eval_look, ← same, modifierAhead, ite_eq_left rfl] at yes
  rw [eval_negative]
  cases h : defaultAhead src pos ctx.mode <;> rw [h] at yes <;>
    cases hx : eval (owner := r) src call ctx pos defaultFollow with
  | hit => simp [hx, lookReply] at yes <;> rfl
  | fail why => cases why <;> simp [hx, lookReply, Failure.speculate] at yes <;> rfl

theorem eval_exportMarker (equals : Bool) :
    eval (owner := r) src call ctx pos (if equals then tok .equal else
      .map Prod.fst (.seq (typeKeyword .kwDefault) (.negative defaultFollow))) =
      exportMarker src ctx pos equals := by
  cases equals with
  | true => exact eval_importToken (by decide)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, eval_map, eval_seq, eval_importWord
      (k := .kwDefault) (by decide), negative_defaultFollow, bindReply_assoc, bindReply_pure,
      exportMarker]
    apply congrArg (bindReply _)
    funext kw p
    cases defaultAhead src p ctx.mode <;> rfl

theorem eval_exportValue (label : Alternative r) (equals : Bool)
    (active : enabled r label ctx = true)
    (owner : r = if equals then .export_assignment else .export_default)
    (tag : label.val = if equals then "equals" else "expression") :
    eval src (run (incremental extra) src d) ctx pos (exportValue label equals) =
      exportValueReply src ctx pos d equals (run (incremental extra) src d) := by
  simp only [exportValue, eval_tag, ite_eq_left active, tag, eval_importMap, eval_seq,
    eval_importWord (k := .kwExport) (by decide), eval_within, eval_exportMarker, eval_choice,
    eval_ref, missingExpression_result, eval_incremental_checkedStop, bindReply_assoc, bindReply_pure,
    exportValueReply, exportValueTail, exportValueOperand, recoverExpression, missingExpressionReply,
    moduleFinish, exportValueNode, ← owner]
  rfl

theorem run_incremental_export_assignment (d : Nat) (on : extra .export_assignment = true) :
    run (incremental extra) src (d + 1) .export_assignment ctx pos =
      exportValueReply src ctx pos d true (run (incremental extra) src d) := by
  rw [run, incremental_step (body := exportAssignment) on rfl]
  exact eval_exportValue (r := .export_assignment) ⟨"equals", by decide⟩ true rfl rfl rfl

theorem run_incremental_export_default (d : Nat) (on : extra .export_default = true) :
    run (incremental extra) src (d + 1) .export_default ctx pos =
      exportValueReply src ctx pos d false (run (incremental extra) src d) := by
  rw [run, incremental_step (body := exportDefault) on rfl]
  exact eval_exportValue (r := .export_default) ⟨"expression", by decide⟩ false rfl rfl rfl

end Spec.TypeScript.Full
