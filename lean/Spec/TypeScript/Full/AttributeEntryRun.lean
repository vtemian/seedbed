import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.AttributeEntryEval

namespace Spec.TypeScript.Full

open Initial

def attributeText (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .stringLiteral then
      .hit (Node.inContext ctx t.span .stringLiteral (stringFields t)) t.span.stop {tokens := [t]}
    else .fail .miss

def attributeValue (src : Read.Input) (ctx : Context) (key : Node) (pos : Nat)
    (child : Reply Node) : Reply Node :=
  bindReply (recoverExpression src (ctx.enter .freshAssignment) pos child) fun expr q =>
    .hit (Node.inContext ctx ⟨key.span.start, expr.span.stop⟩ .importAttribute
      (.child key (.child expr .nil))) q {}

def attributeAfterName (src : Read.Input) (ctx : Context) (read : Nat → Reply Node)
    (key : Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .colon) fun _ p =>
    attributeValue src ctx key p (read p)

def attributePairReply (src : Read.Input) (ctx : Context) (pos : Nat) (read : Nat → Reply Node)
    (label : String) (key : Reply Node) : Reply Node :=
  markReply .attribute_entry label pos (bindReply key (attributeAfterName src ctx read))

def attributeEntryReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) (key : Reply Node) : Reply Node :=
  choiceReply (attributePairReply src ctx pos read "name" key)
    (attributePairReply src ctx pos read "string" (attributeText src ctx pos))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem eval_attributeText :
    Doc.eval src.entry src.bytes call ctx pos attributeString = attributeText src ctx pos := by
  rw [attributeString, Doc.eval_mapWithContext, eval_importToken (src := src) (by decide), importToken, attributeText]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .stringLiteral <;> simp only [h, ↓reduceIte]

private theorem recover_committed (a : Reply Node) :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  cases a with
  | hit => simp [recoverExpression, choiceReply]
  | fail why =>
    cases why
    case miss =>
      rw [recoverExpression_miss, missingExpressionReply]
      split <;> simp
    all_goals simp [recoverExpression, choiceReply]

private theorem cut_value (p : Nat) (a : Reply Node) :
    cutReply p (recoverExpression src ctx pos a) = recoverExpression src ctx pos a :=
  import_cut_stable _ _ (recover_committed a)

theorem attributeAfterName_committed (read : Nat → Reply Node) (key : Node) :
    attributeAfterName src ctx read key pos ≠ .fail .miss := by
  rw [attributeAfterName]
  cases h : typeCloseRequired src ctx pos .colon with
  | fail why => cases why <;> first | exact False.elim (import_required_noMiss h) | simp [bindReply]
  | hit _ q =>
    rw [import_bind_hit, attributeValue]
    cases he : recoverExpression src (ctx.enter .freshAssignment) q (read q) with
    | fail why =>
      cases why <;> first | exact False.elim (recover_committed _ he) | simp [bindReply, prependReply]
    | hit => simp [bindReply, prependReply]

theorem attributeEntry_named (read : Nat → Reply Node) (v : Node) (q : Nat) (tr : Derivation) :
    attributeEntryReply src ctx pos read (.hit v q tr) =
      markReply .attribute_entry "name" pos (prependReply tr (attributeAfterName src ctx read v q)) := by
  rw [attributeEntryReply, attributePairReply, import_bind_hit]
  cases h : attributeAfterName src ctx read v q with
  | fail why =>
    cases why <;> first | rfl | exact False.elim (attributeAfterName_committed _ _ h)
  | hit => rfl

private theorem eval_recover :
    Doc.eval (owner := .attribute_entry) src.entry src.bytes call ctx pos
      (.choice (.ref .assignment_expression) missingExpression) =
      recoverExpression src ctx pos (call .assignment_expression ctx pos) := by
  rw [Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

private theorem eval_attributePair (label : Alternative .attribute_entry)
    (key : Body .attribute_entry Node) (on : enabled _ label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (attributePair label key) =
      attributePairReply src ctx pos (call .assignment_expression (ctx.enter .freshAssignment))
        label.val (Doc.eval src.entry src.bytes call ctx pos key) := by
  simp only [attributePair, Doc.eval_tag, ite_eq_left on, Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut,
    eval_importRequired (src := src) (k := .colon) (by decide), Doc.eval_within,
    attributePairReply, bindReply_assoc, bindReply_pure,
    import_cut_bind, import_cut_required, import_cut_hit]
  congr 1
  apply congrArg (bindReply _)
  funext k q
  rw [attributeAfterName]
  apply congrArg (bindReply _)
  funext _ p
  erw [eval_recover (src := src), cut_value]
  rfl

theorem run_incremental_attribute_entry (d : Nat) (on : extra .attribute_entry = true) :
    Read.run (incremental extra) src (d + 1) .attribute_entry ctx pos =
      attributeEntryReply src ctx pos
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment))
        (Read.run grammar src d .identifier_or_keyword ctx pos) := by
  rw [Read.incremental_step (body := attributeEntry) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos attributeEntry = _
  rw [attributeEntry, Doc.eval_choice, eval_attributePair (src := src) _ _ rfl, eval_attributePair (src := src) _ _ rfl,
    Doc.eval_ref, eval_attributeText (src := src)]
  simp only [Read.incremental_available (r := .identifier_or_keyword) rfl]
  rfl

end Spec.TypeScript.Full
