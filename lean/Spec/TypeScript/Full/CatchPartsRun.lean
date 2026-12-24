import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ControlRun
import Spec.TypeScript.Full.VariableBindingRun

namespace Spec.TypeScript.Full

open Initial

def catchNode (ctx : Context) (start : Nat) (decl : Option Node) (body : Node) : Node :=
  .inContext ctx ⟨start, body.span.stop⟩ .catchClause (.optional decl (.child body .nil))

def catchBody (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (decl : Option Node) (p : Nat) : Reply Node :=
  bindReply (controlBlock src ctx call p) fun body q => .hit (catchNode ctx start decl body) q {}

def catchClose (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (decl : Node) (p : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx p .rightParen) fun _ q =>
    catchBody src ctx call start (some decl) q

def catchDecl (src : Read.Input) (ctx : Context) (call : Call Value) (p : Nat) : Reply Node :=
  bindReply (recoverExpression src ctx p (call .binding_name ctx p)) fun ident q =>
    variableType call ctx ident none q

def catchNeed (src : Read.Input) (ctx : Context) (call : Call Value) (start p : Nat) : Reply Node :=
  bindReply (catchDecl src ctx call p) (catchClose src ctx call start)

def catchBound (src : Read.Input) (ctx : Context) (call : Call Value) (start p : Nat) : Reply Node :=
  bindReply (importToken src ctx p .leftParen) fun _ q => catchNeed src ctx call start q

def catchAfter (src : Read.Input) (ctx : Context) (call : Call Value) (start p : Nat) : Reply Node :=
  bindReply (optReply p (importToken src ctx p .leftParen)) fun left q =>
    match left with
    | none => catchBody src ctx call start none q
    | some _ => catchNeed src ctx call start q

def catchLabel (src : Read.Input) (ctx : Context) (pos : Nat) : String :=
  match importWord src ctx pos .kwCatch with
  | .fail _ => "binding"
  | .hit _ p _ =>
    match importToken src ctx p .leftParen with
    | .fail .miss => "bare"
    | _ => "binding"

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {α β : Type}

theorem controlCommitted {a : Reply α} {next : α → Nat → Reply β}
    (read : a ≠ .fail .miss) (cont : ∀ v p, next v p ≠ .fail .miss) :
    bindReply a next ≠ .fail .miss := by
  cases a with
  | fail why => cases why <;> first | exact False.elim (read rfl) | intro he; cases he
  | hit v q tr =>
    rw [import_bind_hit]
    cases h : next v q with
    | fail why => cases why <;> first | exact False.elim (cont v q h) | intro he; cases he
    | hit => intro h; cases h

theorem controlOptCommitted (p : Nat) (a : Reply α) : optReply p a ≠ .fail .miss := by
  cases a with
  | fail why => cases why <;> simp [optReply]
  | hit => simp [optReply]

theorem controlRecoveryCommitted (a : Reply Node) :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  unfold recoverExpression missingExpressionReply
  cases a with
  | fail why => cases why <;> cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> simp [choiceReply]
  | hit => simp [choiceReply]

theorem catchTypeCommitted (id : Node) :
    variableType call ctx id none pos ≠ .fail .miss := by
  apply controlCommitted (controlOptCommitted _ _)
  intro ty p
  apply controlCommitted (controlOptCommitted _ _)
  intro v q h
  cases h

theorem catchDeclCommitted : catchDecl src ctx call pos ≠ .fail .miss :=
  controlCommitted (controlRecoveryCommitted _) (fun id _ => catchTypeCommitted id)

theorem catchNeedCommitted : catchNeed src ctx call start pos ≠ .fail .miss := by
  apply controlCommitted catchDeclCommitted
  intro decl p
  apply controlCommitted import_required_noMiss
  intro _ _
  apply controlCommitted controlBlock_noMiss
  intro _ _ h
  cases h

private theorem recover_binding (a : Reply Node) :
    recoverExpression src ctx pos (bindReply a (variableAfterName call ctx false)) =
      bindReply (recoverExpression src ctx pos a) (fun ident q => variableType call ctx ident none q) := by
  cases a with
  | fail why =>
    cases why <;> try rfl
    simp only [bindReply, recoverExpression_miss, missingExpressionReply]
    split <;> rfl
  | hit ident q tr =>
    simp only [recoverExpression, choiceReply, import_bind_hit, variableAfterName, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    cases h : variableType call ctx ident none q with
    | hit => rfl
    | fail why => cases why <;> first | rfl | exact False.elim (catchTypeCommitted ident h)

theorem eval_catchBinding :
    Doc.eval src.entry src.bytes call ctx pos catchBinding =
      bindReply (importToken src ctx pos .leftParen) fun _ p =>
        bindReply (catchDecl src ctx call p) fun decl q =>
          bindReply (typeCloseRequired src ctx q .rightParen) fun _ stop =>
            .hit (some decl) stop {} := by
  have decl (p : Nat) : Doc.eval (owner := .catch_clause) src.entry src.bytes call ctx p
      (.choice (variableBinding false) missingExpression) = catchDecl src ctx call p := by
    rw [Doc.eval_choice, eval_variableBinding (src := src), missingExpression_result]
    exact recover_binding _
  have uncut (p : Nat) : cutReply p (catchDecl src ctx call p) = catchDecl src ctx call p :=
    import_cut_stable _ _ catchDeclCommitted
  simp only [catchBinding, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, decl, uncut,
    eval_importToken (src := src) (by decide : TokenKind.leftParen ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightParen ≠ .eof), import_cut_required,
    bindReply_assoc, bindReply_pure]

end Spec.TypeScript.Full
