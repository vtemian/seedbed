import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ImportAttributesEval

namespace Spec.TypeScript.Full

open Initial

def attributeOptionsGuard (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind == .kwWith || t.kind == .kwAssert then .hit t pos {}
    else .fail (.syntaxError t.span.start)

def importOptionsEnd (src : Source) (ctx : Context) (v : Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (importToken src ctx pos .comma)) fun _ q =>
    bindReply (typeCloseReply src ctx q .rightBrace) fun _ stop => .hit v stop {}

def importOptionsAfter (src : Source) (ctx : Context) (pos : Nat) (attrs : Reply Node) : Reply Node :=
  bindReply (cutReply pos attrs) (importOptionsEnd src ctx)

def importOptionsRead (src : Source) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) :
    Reply Node :=
  match attributeOptionsGuard src ctx pos with
  | .fail why => .fail why
  | .hit .. => importOptionsAfter src ctx pos (read pos)

def importOptionsReply (src : Source) (ctx : Context) (pos : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  markReply .import_type_attributes "options" pos
    (bindReply (importToken src ctx pos .comma) fun _ p =>
      bindReply (typeCloseRequired src ctx p .leftBrace) fun _ q => importOptionsRead src ctx read q)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem options_guard :
    eval (owner := .import_type_attributes) src call ctx pos
      (.validate (fun _ t => if t.kind == .kwWith || t.kind == .kwAssert then none
        else some t.span.start) (.peek .normal)) = attributeOptionsGuard src ctx pos := by
  rw [eval, eval, attributeOptionsGuard]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases h : (t.kind == .kwWith || t.kind == .kwAssert) <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem eval_importOptions :
    eval src call ctx pos importTypeAttributes =
      importOptionsReply src ctx pos (call .import_attributes ctx) := by
  simp only [importTypeAttributes, eval_tag, ite_eq_left (show enabled .import_type_attributes
      ⟨"options", by decide⟩ ctx = true by rfl), eval_map, eval_seq, eval_cut, Form.delimited,
    eval_importToken (k := .comma) (by decide), eval_importRequired (k := .leftBrace) (by decide),
    attributeOptions, options_guard, eval_opt, eval_ref, eval_typeCloseReply (kind := .rightBrace)
      (by decide), bindReply_assoc, bindReply_pure, import_cut_bind, import_cut_hit,
    import_cut_twice, import_cut_required, import_cut_opt, import_cut_close, importOptionsReply]
  congr 1
  apply congrArg (bindReply _)
  funext _ p
  apply congrArg (bindReply _)
  funext _ q
  rw [importOptionsRead, attributeOptionsGuard]
  cases scan src q .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases h : (t.kind == .kwWith || t.kind == .kwAssert) <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, cutReply, bindReply_pure, importOptionsAfter] <;> rfl

theorem run_incremental_import_type_attributes (d : Nat)
    (on : extra .import_type_attributes = true) :
    run (incremental extra) src (d + 1) .import_type_attributes ctx pos =
      importOptionsReply src ctx pos (run (incremental extra) src d .import_attributes ctx) := by
  rw [run, incremental_step (body := importTypeAttributes) on rfl]
  exact eval_importOptions (call := run (incremental extra) src d)

end Spec.TypeScript.Full
