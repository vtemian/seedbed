import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportAttributesRun
import Spec.TypeScript.Full.ModuleAttributesEval

namespace Spec.TypeScript.Full

open Initial

def moduleAttributeBlock (src : Read.Input) (ctx : Context) (read : Nat → Reply Node)
    (assertion : Bool) (start pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftBrace) fun _ p =>
    attributeContents src ctx read assertion start p

def moduleAttributeReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) (assertion : Bool) : Reply Node :=
  markReply (if assertion then .assert_clause else .module_attributes)
    (if assertion then "assert" else "with") pos
    (bindReply (importWord src ctx pos (attributeWord assertion)) fun word p =>
      moduleAttributeBlock src ctx read assertion word.span.start p)

def moduleAttributesReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  choiceReply (moduleAttributeReply src ctx pos (call .attribute_entry ctx) false)
    (markReply .module_attributes "assert" pos (call .assert_clause ctx pos))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {assertion : Bool} {r : Rule}

theorem moduleAttributeBlock_committed (read : Nat → Reply Node) :
    moduleAttributeBlock src ctx read assertion start pos ≠ .fail .miss := by
  unfold moduleAttributeBlock
  cases h : typeCloseRequired src ctx pos .leftBrace with
  | fail why => cases why <;> first | exact False.elim (import_required_noMiss h) | simp [bindReply]
  | hit left p =>
    simp only [import_bind_hit, attributeContents]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => simp [prependReply]
    | ok first =>
      unfold commaCollect
      cases e : commaItemsTail src ctx (emptyArrayItems p) read with
      | fail why =>
        cases why <;> first | exact False.elim (commaItemsTail_committed e) | simp [bindReply, prependReply]
      | hit done =>
        simp only [import_bind_hit]
        cases g : attributeFinish assertion first.precedingLineBreak src ctx start done with
        | hit => simp [prependReply]
        | fail why =>
          cases why <;> first | exact False.elim (attributeFinish_committed g) | simp [prependReply]

theorem eval_moduleAttributeList (a : Bool) (label : Alternative r)
    (active : enabled r label ctx = true)
    (owner : r = if a then .assert_clause else .module_attributes)
    (tag : label.val = if a then "assert" else "with") :
    Doc.eval src.entry src.bytes call ctx pos (moduleAttributeList label (attributeWord a) (attributeWord_mem a)) =
      moduleAttributeReply src ctx pos (call .attribute_entry ctx) a := by
  have ne : attributeWord a ≠ .eof := by cases a <;> decide
  simp only [moduleAttributeList, Doc.eval_tag, ite_eq_left active, tag, Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut,
    eval_importWord (src := src) ne, attributeBlock, Form.delimited, Doc.eval_map,
    eval_importRequired (src := src) (k := .leftBrace) (by decide), eval_commaItemsTail (src := src) _ rfl, Doc.eval_ref,
    eval_typeCloseReply (src := src) (kind := .rightBrace) (by decide), bindReply_assoc, bindReply_pure,
    import_cut_bind, import_cut_hit, import_cut_required, import_cut_close, import_cut_twice,
    moduleAttributeReply, moduleAttributeBlock, ← owner]
  congr 1
  apply congrArg (bindReply _)
  funext kw p
  apply congrArg (bindReply _)
  funext left next
  rw [Doc.eval, attributeContents]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
  | error => rfl
  | ok first =>
    simp only [bindReply_pure, import_cut_hit, commaCollect]
    cases h : commaItemsTail src ctx (emptyArrayItems next) (call .attribute_entry ctx) with
    | fail why => cases why <;> first | rfl | exact False.elim (commaItemsTail_committed h)
    | hit done stop =>
      simp only [cutReply, attributeFinish, import_bind_hit, commaItemsTail_span h, Enclosed.span]

theorem run_incremental_assert_clause (d : Nat) (on : extra .assert_clause = true) :
    Read.run (incremental extra) src (d + 1) .assert_clause ctx pos =
      moduleAttributeReply src ctx pos (Read.run (incremental extra) src d .attribute_entry ctx) true := by
  rw [Read.incremental_step (body := assertClause) on rfl (by decide), Read.eval]
  exact eval_moduleAttributeList (src := src) (call := Read.run (incremental extra) src d) true
    (r := .assert_clause) ⟨"assert", by decide⟩ rfl rfl rfl

theorem run_incremental_module_attributes (d : Nat) (on : extra .module_attributes = true) :
    Read.run (incremental extra) src (d + 1) .module_attributes ctx pos =
      moduleAttributesReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := moduleAttributes) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleAttributes = _
  rw [moduleAttributes, Doc.eval_choice, moduleAttributesReply]
  congr 1
  · exact eval_moduleAttributeList (src := src) false (r := .module_attributes) ⟨"with", by decide⟩ rfl rfl rfl

end Spec.TypeScript.Full
