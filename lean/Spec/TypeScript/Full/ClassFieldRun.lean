import Spec.TypeScript.Full.ObjectHeadRun
import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.ClassFieldEval
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

def classFieldValue (ctx : Context) (key : Node) (question bang ty init : Option Node) (stop : Nat) :
    Node :=
  Node.inContext ctx ⟨key.span.start, stop⟩ .propertyDeclaration
    (.optionalMany none (.child key (.optional question (.optional bang
      (.optional ty (.optional init .nil))))))

def fieldFinish (src : Source) (ctx : Context) (d : Nat) (key : Node)
    (question bang ty init : Option Node) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok next =>
    match fieldIssue ctx key ty init next with
    | some p => .fail (.syntaxError p)
    | none => bindReply (checkedStopReply src ctx pos d) fun stop q =>
      .hit (classFieldValue ctx key question bang ty init stop) q {}

def fieldInit (src : Source) (ctx : Context) (d : Nat) (call : Call Value) (key : Node)
    (question bang ty : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .initializer (ctx.enter .fieldInitializer) pos))
    (fieldFinish src ctx d key question bang ty)

def fieldType (src : Source) (ctx : Context) (d : Nat) (call : Call Value) (key : Node)
    (question bang : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .annotation ctx pos))
    (fieldInit src ctx d call key question bang)

def fieldAfterName (src : Source) (ctx : Context) (d : Nat) (call : Call Value) (key : Node)
    (pos : Nat) : Reply Node :=
  bindReply (objectQuestion src ctx pos) fun question p =>
    if question.isNone then
      bindReply (optReply p (call .definite_assignment ctx p))
        (fieldType src ctx d call key question)
    else fieldType src ctx d call key question none p

def fieldReply (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value) : Reply Node :=
  markReply .property_declaration "field" pos
    (bindReply (call .property_name ctx pos) (fieldAfterName src ctx d call))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat}
  {extra : Rule → Bool} {r : Rule} {α β : Type}

theorem bind_validate (f : Context → α → Option Nat) (a : Body r α) (next : α → Nat → Reply β) :
    bindReply (eval src call ctx pos (.validate f a)) next =
      bindReply (eval src call ctx pos a) (fun v p =>
        match f ctx v with
        | some q => .fail (.syntaxError q)
        | none => next v p) := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit v p tr => cases h : f ctx v <;> simp only [h, bindReply]

private theorem fieldChecked (key : Node) (question bang ty init : Option Node) :
    (bindReply (objectFirst src ctx pos) fun next p =>
      match fieldIssue ctx key ty init next with
      | some q => .fail (.syntaxError q)
      | none => bindReply (checkedStopReply src ctx p d) fun stop q =>
        .hit (classFieldValue ctx key question bang ty init stop) q {}) =
      fieldFinish src ctx d key question bang ty init pos := by
  rw [objectFirst, fieldFinish]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => simp only [bindReply_pure]

theorem run_incremental_property_declaration (d : Nat) (on : extra .property_declaration = true) :
    run (incremental extra) src (d + 1) .property_declaration ctx pos =
      fieldReply src ctx pos d (run (incremental extra) src d) := by
  rw [run, incremental_step (body := propertyDeclaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos propertyDeclaration = _
  rw [propertyDeclaration, eval_tag, ite_eq_left (by rfl), eval_importMap, eval_seq,
    bindReply_assoc, bind_validate]
  simp only [fieldMarkers, eval_seq, eval_suffix, ↓eval_objectQuestion, eval_opt, eval_ref,
    eval_within, eval_objectFirst, eval_incremental_checkedStop, bindReply_assoc,
    bindReply_pure, fieldReply]
  congr 2
  funext key p
  congr 1
  funext question q
  split <;> simp only [bindReply_assoc, bindReply_pure]
  case isTrue =>
    congr 1
    funext bang r
    rw [fieldType]
    congr 1
    funext ty position
    rw [fieldInit]
    congr 1
    funext init finish
    exact fieldChecked key question bang ty init
  rw [fieldType]
  congr 1
  funext ty position
  rw [fieldInit]
  congr 1
  funext init finish
  exact fieldChecked key question none ty init

end Spec.TypeScript.Full
