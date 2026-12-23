import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ImportAttributesEval

namespace Spec.TypeScript.Full

open Initial

def attributeWord (assertion : Bool) : TokenKind :=
  if assertion then .kwAssert else .kwWith

theorem attributeWord_mem (assertion : Bool) :
    attributeWord assertion ∈ [TokenKind.kwWith, .kwAssert] := by
  cases assertion <;> decide

def attributeLabel (assertion : Bool) : Alternative .import_attributes :=
  if assertion then ⟨"assert_colon", by decide⟩ else ⟨"with_colon", by decide⟩

def attributeFinish (assertion multiline : Bool) (src : Source) (ctx : Context)
    (start : Nat) (items : Items Node) : Reply Node :=
  bindReply (typeCloseReply src ctx items.span.stop .rightBrace) fun right q =>
    .hit (Node.inContext ctx ⟨start, right.span.stop⟩ .importAttributes
      (.token (attributeWord assertion) (attributeWord_mem assertion)
        (.many items (.flag multiline .nil)))) q {}

def attributeContents (src : Source) (ctx : Context) (read : Nat → Reply Node)
    (assertion : Bool) (start pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first =>
    commaCollect src ctx (emptyArrayItems pos) read
      (attributeFinish assertion first.precedingLineBreak src ctx start)

def attributeColon (src : Source) (ctx : Context) (read : Nat → Reply Node)
    (assertion : Bool) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .colon) fun _ next =>
    bindReply (typeCloseRequired src ctx next .leftBrace) fun left q =>
      attributeContents src ctx read assertion left.span.start q

def attributeClauseReply (src : Source) (ctx : Context) (read : Nat → Reply Node)
    (pos : Nat) (assertion : Bool) : Reply Node :=
  markReply .import_attributes (attributeLabel assertion).val pos
    (bindReply (importWord src ctx pos (attributeWord assertion)) fun _ q =>
      attributeColon src ctx read assertion q)

def importAttributesReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  choiceReply (attributeClauseReply src ctx read pos false)
    (attributeClauseReply src ctx read pos true)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {assertion multiline : Bool} {items : Items Node}

theorem attributeFinish_committed :
    attributeFinish assertion multiline src ctx start items ≠ .fail .miss := by
  unfold attributeFinish
  cases h : typeCloseReply src ctx items.span.stop .rightBrace with
  | hit => simp [bindReply]
  | fail why => cases why <;> first | exact False.elim (typeCloseReply_committed h) | simp [bindReply]

theorem attributeFinish_settled (owner : Rule) :
    attributeFinish assertion multiline src ctx start items ≠ .fail (.pending owner) := by
  unfold attributeFinish
  cases h : typeCloseReply src ctx items.span.stop .rightBrace with
  | hit => simp [bindReply]
  | fail why =>
    simp only [bindReply]
    intro bad
    exact typeCloseReply_settled owner (h.trans (by cases bad; rfl))

theorem attributeColon_committed (read : Nat → Reply Node) (a : Bool) :
    attributeColon src ctx read a pos ≠ .fail .miss := by
  unfold attributeColon
  cases h : typeCloseRequired src ctx pos .colon with
  | fail why => cases why <;> first | exact False.elim (import_required_noMiss h) | simp [bindReply]
  | hit _ q =>
    rw [import_bind_hit]
    cases b : typeCloseRequired src ctx q .leftBrace with
    | fail why =>
      cases why <;> first | exact False.elim (import_required_noMiss b) | simp [bindReply, prependReply]
    | hit left p =>
      simp only [import_bind_hit, attributeContents]
      cases scan src p .normal ctx.mode with
      | error => simp [prependReply]
      | ok first =>
        unfold commaCollect
        cases e : commaItemsTail src ctx (emptyArrayItems p) read with
        | fail why =>
          cases why <;> first | exact False.elim (commaItemsTail_committed e) | simp [bindReply, prependReply]
        | hit done =>
          rw [import_bind_hit]
          cases g : attributeFinish a first.precedingLineBreak src ctx left.span.start done with
          | hit => simp [prependReply]
          | fail why =>
            cases why <;> first | exact False.elim (attributeFinish_committed g) | simp [prependReply]

private theorem eval_attributeClause (a : Bool) :
    eval src call ctx pos (attributeClause (attributeLabel a) (attributeWord a)
      (attributeWord_mem a)) = attributeClauseReply src ctx (call .attribute_entry ctx) pos a := by
  have active : enabled .import_attributes (attributeLabel a) ctx = true := by cases a <;> rfl
  have ne : attributeWord a ≠ .eof := by cases a <;> decide
  simp only [attributeClause, eval_tag, ite_eq_left active, eval_importMap, eval_seq, eval_cut,
    eval_importWord ne, eval_importRequired (k := .colon) (by decide), attributeBlock,
    Form.delimited, eval_map, eval_importRequired (k := .leftBrace) (by decide),
    eval_commaItemsTail _ rfl, eval_ref, eval_typeCloseReply (kind := .rightBrace) (by decide),
    bindReply_assoc, bindReply_pure, import_cut_bind, import_cut_hit, import_cut_required,
    import_cut_close, import_cut_twice, attributeClauseReply, attributeColon]
  congr 1
  apply congrArg (bindReply _)
  funext _ q
  apply congrArg (bindReply _)
  funext _ p
  apply congrArg (bindReply _)
  funext left next
  rw [eval, attributeContents]
  cases scan src next .normal ctx.mode with
  | error => rfl
  | ok first =>
    simp only [bindReply_pure, import_cut_hit, commaCollect]
    cases h : commaItemsTail src ctx (emptyArrayItems next) (call .attribute_entry ctx) with
    | fail why => cases why <;> first | rfl | exact False.elim (commaItemsTail_committed h)
    | hit done stop =>
      simp only [cutReply, attributeFinish, commaItemsTail_span h, Enclosed.span]

theorem run_incremental_import_attributes (d : Nat) (on : extra .import_attributes = true) :
    run (incremental extra) src (d + 1) .import_attributes ctx pos =
      importAttributesReply src ctx pos (run (incremental extra) src d .attribute_entry ctx) := by
  rw [run, incremental_step (body := importAttributes) on rfl]
  change eval src (run (incremental extra) src d) ctx pos importAttributes = _
  rw [importAttributes, eval_choice]
  exact congrArg₂ choiceReply (eval_attributeClause false) (eval_attributeClause true)

end Spec.TypeScript.Full
