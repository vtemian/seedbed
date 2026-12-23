import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

def typeArgumentReply (src : Source) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first =>
    if first.kind = .comma then .fail (.syntaxError first.span.start)
    else if typeAheadAt src ctx first then markReply .type_argument "type" pos child
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {r : Rule} {read : Nat → Reply Node}

private theorem eval_argumentStart :
    eval src call ctx pos typeArgumentStart =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok first =>
        if first.kind = .comma then .fail (.syntaxError first.span.start)
        else if typeAheadAt src ctx first then .hit () pos {} else .fail .miss := by
  rw [typeArgumentStart_result]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    by_cases hp : first.kind = .leftParen
    · have ne : first.kind ≠ .comma := by rw [hp]; decide
      simp only [ite_eq_left hp, ite_eq_right ne, groupedTypeStart_result hs hp, typeAheadAt]
    · simp only [ite_eq_right hp, typeAheadAt, typeLeadAt, Bool.false_eq_true, ↓reduceIte]

theorem eval_typeArgumentReply :
    eval src call ctx pos typeArgument = typeArgumentReply src ctx pos (call .type ctx pos) := by
  rw [typeArgument, eval_tag, ite_eq_left (by rfl), eval, eval, eval_argumentStart,
    typeArgumentReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    by_cases hc : first.kind = .comma
    · simp only [ite_eq_left hc]; rfl
    simp only [ite_eq_right hc]
    cases typeAheadAt src ctx first with
    | false => rfl
    | true =>
      simp only [↓reduceIte, eval_ref]
      cases call .type ctx pos <;> simp [Derivation.append]

theorem run_incremental_type_argument (d : Nat) (on : extra .type_argument = true) :
    run (incremental extra) src (d + 1) .type_argument ctx pos =
      typeArgumentReply src ctx pos (run (incremental extra) src d .type ctx pos) := by
  rw [run, incremental_step (body := typeArgument) on rfl]
  exact eval_typeArgumentReply (call := run (incremental extra) src d)

def angleItem (src : Source) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) : Reply Node :=
  if ctx.flags.typeProbe then
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind = .comma then .hit (Node.missingType ctx pos) pos {} else read pos
  else read pos

theorem eval_angleItemReply :
    eval src call ctx pos (typeListItem (r := r)) =
      angleItem src ctx (call .type_argument ctx) pos := by
  rw [typeListItem, eval_choice, missingTypeArgument_result, eval_ref, angleItem]
  cases ctx.flags.typeProbe with
  | false => rfl
  | true =>
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => by_cases hk : t.kind = .comma <;> simp only [hk, ↓reduceIte] <;> rfl

theorem angleItem_progress (h : ArrayProgress src read) :
    CommaProgress src (angleItem src ctx read) := by
  intro p v q tr valid hit
  unfold angleItem at hit
  split at hit
  · split at hit
    · contradiction
    split at hit
    · cases hit; exact ⟨Nat.le_refl _, valid⟩
    · exact h.comma valid hit
  · exact h.comma valid hit

theorem angleHole_after {t : Token} (items : Items Node)
    (hs : scan src items.span.stop .normal ctx.mode = .ok t) (hk : t.kind = .comma) :
    commaAfterReply src ctx items (Node.missingType ctx items.span.stop) items.span.stop =
      .hit (pushArray items (Node.missingType ctx items.span.stop) t.span.stop true)
        t.span.stop {tokens := [t]} := by
  simp [commaAfterReply, namedCommaReply, namedCommaToken, hs, hk]

end Spec.TypeScript.Full
