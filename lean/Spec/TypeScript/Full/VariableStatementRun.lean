import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.VariableAhead

namespace Spec.TypeScript.Full

open Initial

def variableStatementFinish (src : Read.Input) (ctx : Context) (d : Nat) (group : Node)
    (pos : Nat) : Reply Node :=
  bindReply (Read.checkedStopReply src ctx pos d) fun stop next =>
    .hit (Node.inContext ctx ⟨group.span.start, stop⟩ .variableStatement
      (.optionalMany none (.child group .nil))) next {}

def variableStatementBody (src : Read.Input) (ctx : Context) (d pos : Nat) (call : Call Value) :
    Reply Node :=
  bindReply (call .declaration_list (ctx.enter .allowIn) pos) (variableStatementFinish src ctx d)

def variableStatementReply (src : Read.Input) (ctx : Context) (d pos : Nat) (call : Call Value) :
    Reply Node :=
  match variableAhead src ctx pos with
  | none => .fail .miss
  | some kind => markReply .variable_statement kind.description pos
      (variableStatementBody src ctx d pos call)

private def part (kind : DeclarationKind) : Body .variable_statement Node :=
  variablePart ⟨kind.description, by cases kind <;> decide⟩ kind.lead

private def partReply (kind : DeclarationKind) (ahead : Option DeclarationKind)
    (pos : Nat) (body : Reply Node) : Reply Node :=
  if ahead = some kind then markReply .variable_statement kind.description pos body else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem eval_part (kind : DeclarationKind) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (part kind) =
      partReply kind (variableAhead src ctx pos) pos
        (variableStatementBody src ctx d pos (Read.run (incremental extra) src d)) := by
  rw [part, variablePart, Doc.eval_tag, ite_eq_left (by cases kind <;> rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_variableLook (src := src), Doc.eval_within, Doc.eval_ref,
    eval_incremental_checkedStop (src := src), variableStatementBody, partReply,
    bindReply_assoc, bindReply_pure]
  split <;> first | rfl | rw [bindReply_pure]; rfl

private theorem parts (ahead : Option DeclarationKind) (body : Reply Node) (pos : Nat) :
    choiceReply (partReply .var ahead pos body)
      (choiceReply (partReply .letBinding ahead pos body)
        (choiceReply (partReply .const ahead pos body)
          (choiceReply (partReply .usingResource ahead pos body)
            (partReply .awaitUsing ahead pos body)))) =
      match ahead with
      | none => .fail .miss
      | some k => markReply .variable_statement k.description pos body := by
  cases ahead with
  | none => rfl
  | some kind =>
    cases kind <;> cases body with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem run_incremental_variable_statement (d : Nat) (on : extra .variable_statement = true) :
    Read.run (incremental extra) src (d + 1) .variable_statement ctx pos =
      variableStatementReply src ctx d pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := variableStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
    (.choice (part .var) (.choice (part .letBinding) (.choice (part .const)
      (.choice (part .usingResource) (part .awaitUsing))))) = _
  simp only [Doc.eval_choice, eval_part (src := src), parts, variableStatementReply]

end Spec.TypeScript.Full
