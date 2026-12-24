import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {head : Body .arrow_function ArrowHead} {body : Body .arrow_function Node}
  {h : ArrowHead} {n : Node}

theorem possibleArrow_rollback
    (hit : eval src call ctx pos (.seq (.attempt head) body) = .hit (h, n) stop tr)
    (needs : arrowNeedsColon ctx (h, n) = true)
    (missing : eval (owner := .arrow_function) src call ctx stop (.look (tok .colon)) = .fail .miss) :
    eval src call ctx pos (opt (possibleArrow head body)) = .hit none pos {} := by
  have noColon : eval src call ctx pos
      (.suffix arrowNeedsColon (.seq (.attempt head) body) (.look (tok .colon))) =
      .hit ((h, n), none) stop tr := eval_suffix_none.mpr ⟨hit, Or.inr missing⟩
  rw [eval_opt, possibleArrow, eval_mapWithContext, eval, noColon]
  simp [needs, optReply]

theorem possibleArrow_colon
    (hit : eval src call ctx pos (.seq (.attempt head) body) = .hit (h, n) stop tr)
    (needs : arrowNeedsColon ctx (h, n) = true)
    (colon : eval (owner := .arrow_function) src call ctx stop (.look (tok .colon)) = .hit () stop {}) :
    eval src call ctx pos (possibleArrow head body) = .hit (ArrowHead.build ctx h n) stop tr := by
  have found : eval src call ctx pos
      (.suffix arrowNeedsColon (.seq (.attempt head) body) (.look (tok .colon))) =
      .hit ((h, n), some ()) stop tr := eval_suffix_some.mpr
    ⟨stop, tr, {}, hit, needs, colon, by simp [Derivation.append]⟩
  rw [possibleArrow, eval_mapWithContext, eval, found]
  simp [needs]

theorem possibleArrow_unrestricted
    (hit : eval src call ctx pos (.seq (.attempt head) body) = .hit (h, n) stop tr)
    (free : arrowNeedsColon ctx (h, n) = false) :
    eval src call ctx pos (possibleArrow head body) = .hit (ArrowHead.build ctx h n) stop tr := by
  rw [possibleArrow, eval_mapWithContext, eval, eval_suffix_skip _ _ _ _ _ _ _ hit free]
  simp [free]

end Spec.TypeScript.Full
