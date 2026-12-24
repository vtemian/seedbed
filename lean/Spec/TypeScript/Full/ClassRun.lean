import Spec.TypeScript.Full.ClassCoreRun
import Spec.TypeScript.Full.ModifierGroupRun

namespace Spec.TypeScript.Full

open Initial

def classDecorators (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply (Option (Items Node)) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .at then optReply pos (modifierGroupsReply src d extra ctx pos)
    else .hit none pos {}

def classExpressionScope (ctx : Context) (mods : Option (Items Node)) :=
  ctx.enter (.declarationHead (mods.bind exportModifier) false)

def classExpressionReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .class_expression "class" pos
    (bindReply (classDecorators src ctx pos d extra) fun mods q =>
      classCoreReply src (classExpressionScope ctx mods) q (run (incremental extra) src d) true mods)

def classDeclarationReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .class_declaration "class" pos
    (classCoreReply src ctx pos (run (incremental extra) src d) false none)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {r : Rule}
  {extra : Rule → Bool}

private theorem classScoped {α β} (scope : α → Scope) (a : Body r α) (b : Body r β) :
    eval src call ctx pos (.scopedSeq scope a b) =
      bindReply (eval src call ctx pos a) fun x p =>
        bindReply (eval src call (ctx.enter (scope x)) p b) fun y q => .hit (x, y) q {} := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit x p =>
    cases h : eval src call (ctx.enter (scope x)) p b <;> simp [bindReply, h, Derivation.append]

private theorem classContext :
    eval (owner := r) src call ctx pos .context = .hit ctx pos {} := rfl

theorem eval_classCore (expression : Bool) (mods : Option (Items Node)) :
    bindReply (eval (owner := r) src call ctx pos (classCore expression))
      (fun v q => .hit (classApply mods v) q {}) =
      classCoreReply src ctx pos call expression mods := by
  simp only [classCore, eval_importMap, eval_seq, eval_cut, eval_opt_className]
  simp only [eval_importWord (by decide : TokenKind.kwClass ≠ .eof), eval_opt, eval_ref, classScoped,
    classContext, eval_seq, eval_heritageClauses, eval_classGate, bindReply_assoc, bindReply_pure,
    import_cut_bind, cut_className, import_cut_opt, cut_classGather, cut_classGate,
    import_cut_hit, classCoreReply, classNamed, classParameters, classHeritage, classMembers,
    ClassLead.node, classScope]

theorem eval_classDecorators :
    eval (owner := .class_expression) src (run (incremental extra) src d) ctx pos
      (opt (.map Prod.snd (.seq (nextKind .at) modifierGroups))) =
      classDecorators src ctx pos d extra := by
  rw [eval_opt, eval, eval, nextKind, eval, eval, classDecorators]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .at
    · simp only [beq_iff_eq, ite_eq_left h, eval_modifierGroups]
      cases modifierGroupsReply src d extra ctx pos <;> simp [Derivation.append]
    simp [h, optReply]

theorem run_incremental_class_declaration (d : Nat) (on : extra .class_declaration = true) :
    run (incremental extra) src (d + 1) .class_declaration ctx pos =
      classDeclarationReply src ctx pos d extra := by
  rw [run, incremental_step (body := classDeclaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos classDeclaration = _
  rw [classDeclaration, eval_tag, ite_eq_left (by rfl), classDeclarationReply,
    ← eval_classCore (r := .class_declaration)]
  cases eval (owner := .class_declaration) src (run (incremental extra) src d) ctx pos
      (classCore false) <;> simp [bindReply, classApply, Derivation.append]

theorem run_incremental_class_expression (d : Nat) (on : extra .class_expression = true) :
    run (incremental extra) src (d + 1) .class_expression ctx pos =
      classExpressionReply src ctx pos d extra := by
  rw [run, incremental_step (body := classExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos classExpression = _
  rw [classExpression, eval_tag, ite_eq_left (by rfl), eval_map, classScoped,
    eval_classDecorators, bindReply_assoc, classExpressionReply]
  simp only [bindReply_assoc, bindReply_pure, classExpressionScope,
    ← eval_classCore (r := .class_expression)]
  congr 2
  funext mods p
  cases mods <;> rfl

end Spec.TypeScript.Full
