import Spec.TypeScript.Full.JSDocNamepathEval
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

def jsdocPathAllowed (src : Source) (mode : Mode) (wordStop stop : Nat) : Bool :=
  if wordStop < stop then
    match scan src stop .normal mode with
    | .error _ => false
    | .ok next => next.leading.isEmpty
  else true

def jsdocNamepathReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwModule then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match scan src pos .jsdocNamepath ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok t =>
          if t.kind = .jsdocNamepath then
            if jsdocPathAllowed src ctx.mode kw.span.stop t.span.stop then
              .hit (Node.inContext ctx t.span .jSDocNamepathType (.derived .nil)) t.span.stop
                ⟨[t], [⟨.jsdoc_namepath_type, "module", pos, t.span.stop⟩]⟩
            else .fail (.syntaxError t.span.stop)
          else .fail .miss
    else .fail .miss

theorem run_jsdoc_namepath_type {src : Source} {ctx : Context} {pos : Nat} (d : Nat) :
    run grammar src (d + 1) .jsdoc_namepath_type ctx pos = jsdocNamepathReply src ctx pos := by
  change eval src (run grammar src d) ctx pos jsdocNamepathType = _
  rw [jsdocNamepathType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, eval,
    jsdocModule, eval, eval, eval, jsdocNamepathReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwModule
    · simp only [beq_iff_eq, ite_eq_left hk]
      by_cases he : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
      · simp only [ite_eq_left he, markReply]
      simp only [ite_eq_right he]
      rw [eval]
      cases scan src pos .jsdocNamepath ctx.mode with
      | error => rfl
      | ok t =>
        by_cases ht : t.kind = .jsdocNamepath
        · have hn : t.kind ≠ .eof := by rw [ht]; decide
          simp only [ite_eq_left (And.intro ht hn), ite_eq_left ht, decide_eq_true_eq,
            jsdocPathAllowed, jsdocPathBoundary_result]
          by_cases hx : kw.span.stop < t.span.stop
          · simp only [ite_eq_left hx]
            cases scan src t.span.stop .normal ctx.mode with
            | error => rfl
            | ok next =>
              cases hl : next.leading <;> simp [hl, markReply, Derivation.append]
          · simp only [ite_eq_right hx]; rfl
        · simp [ht, markReply]
    · simp [hk, markReply]

end Spec.TypeScript.Full
