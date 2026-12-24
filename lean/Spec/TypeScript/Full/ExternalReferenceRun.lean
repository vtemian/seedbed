import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ImportEval

namespace Spec.TypeScript.Full

open Initial

def externalFinish (src : Source) (ctx : Context) (start : Nat) (value : Node)
    (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightParen) fun right stop =>
    .hit (Node.inContext ctx ⟨start, right.span.stop⟩ .externalModuleReference (.child value .nil)) stop {}

def externalOperand (src : Source) (ctx : Context) (start pos : Nat)
    (child : Reply Node) : Reply Node :=
  bindReply (recoverExpression src ctx pos child) (externalFinish src ctx start)

def externalReference (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  markReply .external_module_reference "require" pos
    (match scan src pos .normal ctx.mode with
    | .error _ => .fail .miss
    | .ok kw =>
      if kw.kind = .kwRequire then
        match scan src kw.span.stop .normal ctx.mode with
        | .error _ => .fail .miss
        | .ok left =>
          if left.kind = .leftParen then
            if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
              .fail (.syntaxError kw.span.start)
            else prependReply {tokens := [kw, left]} (externalOperand src ctx
              kw.span.start left.span.stop (read left.span.stop))
          else .fail .miss
      else .fail .miss)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {r : Rule}

theorem eval_recoverSpecifier :
    eval (owner := r) src call ctx pos (.choice (.ref .module_specifier) missingExpression) =
      recoverExpression src ctx pos (call .module_specifier ctx pos) := by
  rw [eval_choice, eval_ref, missingExpression_result]
  rfl

theorem recover_committed (a : Reply Node) :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  cases a with
  | hit => simp [recoverExpression, choiceReply]
  | fail why =>
    cases why <;> try simp [recoverExpression, choiceReply]
    unfold missingExpressionReply
    split <;> simp

theorem cut_recovered (a : Reply Node) :
    cutReply start (recoverExpression src ctx pos a) = recoverExpression src ctx pos a :=
  import_cut_stable _ _ (recover_committed _)

private theorem eval_requireLook :
    eval (owner := .external_module_reference) src call ctx pos
        (.look (.seq (tok .kwRequire) (tok .leftParen))) =
      match scan src pos .normal ctx.mode with
      | .error _ => .fail .miss
      | .ok kw =>
        if kw.kind = .kwRequire then
          match scan src kw.span.stop .normal ctx.mode with
          | .error _ => .fail .miss
          | .ok left => if left.kind = .leftParen then .hit () pos {} else .fail .miss
        else .fail .miss := by
  rw [eval_look, eval_seq, eval_importToken (by decide)]
  simp only [eval_importToken (k := .leftParen) (by decide), importToken]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwRequire
    case neg => simp [hk, bindReply, lookReply, Failure.speculate]
    simp only [ite_eq_left hk, bindReply]
    cases scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok left =>
      by_cases good : left.kind = .leftParen <;>
        simp only [good, ↓reduceIte] <;> rfl

theorem eval_externalModuleReference :
    eval src call ctx pos externalModuleReference =
      externalReference src ctx pos (call .module_specifier ctx) := by
  simp only [externalModuleReference, eval_tag, ite_eq_left (show enabled .external_module_reference
      ⟨"require", by decide⟩ ctx = true by rfl), eval_importMap, eval_map, eval_seq,
    eval_requireLook, eval_importWord (k := .kwRequire) (by decide),
    Form.delimited, eval_cut, eval_importRequired (k := .rightParen) (by decide),
    eval_importToken (k := .leftParen) (by decide), bindReply_assoc, bindReply_pure, import_cut_bind,
    import_cut_hit, import_cut_required, Enclosed.span,
    externalReference]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwRequire
    case neg => simp only [ite_eq_right hk]; rfl
    simp only [ite_eq_left hk]
    cases hl : scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok left =>
      by_cases good : left.kind = .leftParen
      case neg => simp only [ite_eq_right good]; rfl
      simp only [ite_eq_left good, bindReply_pure, importWord, hs, ite_eq_left hk]
      split
      · rfl
      simp only [import_bind_hit, importToken, hl, ite_eq_left good,
        import_cut_hit, prependReply_append, externalOperand]
      erw [eval_recoverSpecifier, cut_recovered, cut_recovered]
      rfl

theorem run_incremental_external_module_reference (d : Nat)
    (on : extra .external_module_reference = true) :
    run (incremental extra) src (d + 1) .external_module_reference ctx pos =
      externalReference src ctx pos (run (incremental extra) src d .module_specifier ctx) := by
  rw [run, incremental_step (body := externalModuleReference) on rfl]
  exact eval_externalModuleReference (call := run (incremental extra) src d)

end Spec.TypeScript.Full
