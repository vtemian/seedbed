import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ClassCoreRun
import Spec.TypeScript.Full.ModifierGroupRun

namespace Spec.TypeScript.Full

open Initial

def classDecorators (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply (Option (Items Node)) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .at then optReply pos (modifierGroupsReply src d extra ctx pos)
    else .hit none pos {}

def classExpressionScope (ctx : Context) (mods : Option (Items Node)) :=
  ctx.enter (.declarationHead (mods.bind exportModifier) false)

def classExpressionReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .class_expression "class" pos
    (bindReply (classDecorators src ctx pos d extra) fun mods q =>
      classCoreReply src (classExpressionScope ctx mods) q (Read.run (incremental extra) src d) true mods)

def classDeclarationReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .class_declaration "class" pos
    (classCoreReply src ctx pos (Read.run (incremental extra) src d) false none)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {r : Rule}
  {extra : Rule → Bool}

private theorem classScoped {α β} (scope : α → Scope) (a : Body r α) (b : Body r β) :
    Doc.eval src.entry src.bytes call ctx pos (.scopedSeq scope a b) =
      bindReply (Doc.eval src.entry src.bytes call ctx pos a) fun x p =>
        bindReply (Doc.eval src.entry src.bytes call (ctx.enter (scope x)) p b) fun y q => .hit (x, y) q {} := by
  rw [Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos a with
  | fail => rfl
  | hit x p =>
    cases h : Doc.eval src.entry src.bytes call (ctx.enter (scope x)) p b <;> simp [bindReply, h, Derivation.append]

private theorem classContext :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos .context = .hit ctx pos {} := rfl

theorem eval_classCore (expression : Bool) (mods : Option (Items Node)) :
    bindReply (Doc.eval (owner := r) src.entry src.bytes call ctx pos (classCore expression))
      (fun v q => .hit (classApply mods v) q {}) =
      classCoreReply src ctx pos call expression mods := by
  simp only [classCore, Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut, eval_opt_className (src := src)]
  simp only [eval_importWord (src := src) (by decide : TokenKind.kwClass ≠ .eof), Doc.eval_opt, Doc.eval_ref, classScoped,
    classContext, Doc.eval_seq, eval_heritageClauses (src := src), eval_classGate (src := src), bindReply_assoc, bindReply_pure,
    import_cut_bind, cut_className, import_cut_opt, cut_classGather, cut_classGate,
    import_cut_hit, classCoreReply, classNamed, classParameters, classHeritage, classMembers,
    ClassLead.node, classScope]

theorem eval_classDecorators :
    Doc.eval (owner := .class_expression) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (opt (.map Prod.snd (.seq (nextKind .at) modifierGroups))) =
      classDecorators src ctx pos d extra := by
  rw [Doc.eval_opt, Doc.eval, Doc.eval, nextKind, Doc.eval, Doc.eval, classDecorators]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .at
    · simp only [beq_iff_eq, ite_eq_left h, eval_modifierGroups (src := src)]
      cases modifierGroupsReply src d extra ctx pos <;> simp [Derivation.append]
    simp [h, optReply]

theorem run_incremental_class_declaration (d : Nat) (on : extra .class_declaration = true) :
    Read.run (incremental extra) src (d + 1) .class_declaration ctx pos =
      classDeclarationReply src ctx pos d extra := by
  rw [Read.incremental_step (body := classDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos classDeclaration = _
  rw [classDeclaration, Doc.eval_tag, ite_eq_left (by rfl), classDeclarationReply,
    ← eval_classCore (src := src) (r := .class_declaration)]
  cases Doc.eval (owner := .class_declaration) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (classCore false) <;> simp [bindReply, classApply, Derivation.append]

theorem run_incremental_class_expression (d : Nat) (on : extra .class_expression = true) :
    Read.run (incremental extra) src (d + 1) .class_expression ctx pos =
      classExpressionReply src ctx pos d extra := by
  rw [Read.incremental_step (body := classExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos classExpression = _
  rw [classExpression, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, classScoped,
    eval_classDecorators (src := src), bindReply_assoc, classExpressionReply]
  simp only [bindReply_assoc, bindReply_pure, classExpressionScope,
    ← eval_classCore (src := src) (r := .class_expression)]
  congr 2
  funext mods p
  cases mods <;> rfl

end Spec.TypeScript.Full
