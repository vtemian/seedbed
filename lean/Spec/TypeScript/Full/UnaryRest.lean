import Spec.TypeScript.Full.UpdateRun
import Spec.TypeScript.Full.AssertionEntry
import Spec.TypeScript.Full.AwaitRun

namespace Spec.TypeScript.Full

open Initial

def unaryFallback (ctx : Context) (pos : Nat) (jsx : Bool) (call : Call Value) : Reply Node :=
  let inner := ctx.enter (.jsx .expression)
  if jsx then markReply .unary_expression "jsx" pos (cutReply pos (jsxRootRead inner call pos))
  else markReply .unary_expression "update" pos (call .update_expression inner pos)

def unaryIsJsx (ctx : Context) (t : Token) : Bool :=
  ctx.mode == .tsx && ctx.flags.jsxEntry == .unary && t.kind == .less

def unaryRest (ctx : Context) (pos : Nat) (t : Token) (call : Call Value) : Reply Node :=
  choiceReply (markReply .unary_expression "await" pos (call .await_expression ctx pos))
    (choiceReply (markReply .unary_expression "assertion" pos (call .type_assertion ctx pos))
      (unaryFallback ctx pos (unaryIsJsx ctx t) call))

variable {src : Source} {ctx : Context} {pos d : Nat} {t : Token} {extra : Rule → Bool}

private theorem jsx_choice (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx pos
      (.choice unaryJsx (.tag ⟨"update", by decide⟩
        (.within (.jsx .expression) (.ref .update_expression)))) =
      unaryFallback ctx pos (unaryIsJsx ctx t) (run (incremental extra) src d) := by
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_within, eval_ref,
    unaryJsx, eval_tag, unaryFallback, unaryIsJsx]
  cases mode : ctx.mode with
  | ts =>
    rw [ite_eq_right (by simp [enabled, Rule.alts, group, mode])]
    rfl
  | tsx =>
    rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode])]
    rw [eval, eval, eval, eval, hs]
    simp only [beq_self_eq_true, Bool.true_and]
    by_cases start : (ctx.flags.jsxEntry == .unary && t.kind == .less) = true
    · simp only [ite_eq_left start, eval_cut, jsxRoot_result, jsxRootRead]
      cases choiceReply (run (incremental extra) src d .jsx_fragment (ctx.enter (.jsx .expression)) pos)
          (run (incremental extra) src d .jsx_element (ctx.enter (.jsx .expression)) pos) with
      | fail why => cases why <;> rfl
      | hit => simp [cutReply, choiceReply, markReply, Derivation.append]
    · simp only [ite_eq_right start]
      rfl

theorem eval_unaryRest (hs : scan src pos .normal ctx.mode = .ok t)
    (active : extra .type_assertion = true) :
    eval src (run (incremental extra) src d) ctx pos
      (.choice (.tag ⟨"await", by decide⟩ (.ref .await_expression))
        (.choice (.tag ⟨"assertion", by decide⟩ (.ref .type_assertion))
          (.choice unaryJsx (.tag ⟨"update", by decide⟩
            (.within (.jsx .expression) (.ref .update_expression)))))) =
      unaryRest ctx pos t (run (incremental extra) src d) := by
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval_choice, eval_tag,
    jsx_choice hs, unaryRest]
  cases mode : ctx.mode with
  | ts => rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), eval_ref]
  | tsx =>
    rw [ite_eq_right (by simp [enabled, Rule.alts, group, mode])]
    cases d with
    | zero => rfl
    | succ d =>
      have miss : run (incremental extra) src (d + 1) .type_assertion ctx pos = .fail .miss := by
        rw [run, incremental_step (body := typeAssertion) active rfl]
        exact typeAssertion_tsx mode
      rw [miss]
      rfl

end Spec.TypeScript.Full
