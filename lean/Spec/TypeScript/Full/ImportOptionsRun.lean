import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ImportAttributesEval

namespace Spec.TypeScript.Full

open Initial

def attributeOptionsGuard (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind == .kwWith || t.kind == .kwAssert then .hit t pos {}
    else .fail (.syntaxError t.span.start)

def importOptionsEnd (src : Read.Input) (ctx : Context) (v : Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (importToken src ctx pos .comma)) fun _ q =>
    bindReply (typeCloseReply src ctx q .rightBrace) fun _ stop => .hit v stop {}

def importOptionsAfter (src : Read.Input) (ctx : Context) (pos : Nat) (attrs : Reply Node) : Reply Node :=
  bindReply (cutReply pos attrs) (importOptionsEnd src ctx)

def importOptionsRead (src : Read.Input) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) :
    Reply Node :=
  match attributeOptionsGuard src ctx pos with
  | .fail why => .fail why
  | .hit .. => importOptionsAfter src ctx pos (read pos)

def importOptionsReply (src : Read.Input) (ctx : Context) (pos : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  markReply .import_type_attributes "options" pos
    (bindReply (importToken src ctx pos .comma) fun _ p =>
      bindReply (typeCloseRequired src ctx p .leftBrace) fun _ q => importOptionsRead src ctx read q)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem options_guard :
    Doc.eval (owner := .import_type_attributes) src.entry src.bytes call ctx pos
      (.validate (fun _ t => if t.kind == .kwWith || t.kind == .kwAssert then none
        else some t.span.start) (.peek .normal)) = attributeOptionsGuard src ctx pos := by
  rw [Doc.eval, Doc.eval, attributeOptionsGuard]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases h : (t.kind == .kwWith || t.kind == .kwAssert) <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem eval_importOptions :
    Doc.eval src.entry src.bytes call ctx pos importTypeAttributes =
      importOptionsReply src ctx pos (call .import_attributes ctx) := by
  simp only [importTypeAttributes, Doc.eval_tag, ite_eq_left (show enabled .import_type_attributes
      ⟨"options", by decide⟩ ctx = true by rfl), Doc.eval_map, Doc.eval_seq, Doc.eval_cut, Form.delimited,
    eval_importToken (src := src) (k := .comma) (by decide), eval_importRequired (src := src) (k := .leftBrace) (by decide),
    attributeOptions, options_guard, Doc.eval_opt, Doc.eval_ref, eval_typeCloseReply (src := src) (kind := .rightBrace)
      (by decide), bindReply_assoc, bindReply_pure, import_cut_bind, import_cut_hit,
    import_cut_twice, import_cut_required, import_cut_opt, import_cut_close, importOptionsReply]
  congr 1
  apply congrArg (bindReply _)
  funext _ p
  apply congrArg (bindReply _)
  funext _ q
  rw [importOptionsRead, attributeOptionsGuard]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | error => rfl
  | ok t =>
    cases h : (t.kind == .kwWith || t.kind == .kwAssert) <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, cutReply, bindReply_pure, importOptionsAfter] <;> rfl

theorem run_incremental_import_type_attributes (d : Nat)
    (on : extra .import_type_attributes = true) :
    Read.run (incremental extra) src (d + 1) .import_type_attributes ctx pos =
      importOptionsReply src ctx pos (Read.run (incremental extra) src d .import_attributes ctx) := by
  rw [Read.incremental_step (body := importTypeAttributes) on rfl (by decide), Read.eval]
  exact eval_importOptions (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
