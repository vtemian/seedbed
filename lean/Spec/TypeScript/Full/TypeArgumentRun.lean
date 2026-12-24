import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

def typeArgumentReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    if first.kind = .comma then .fail (.syntaxError first.span.start)
    else if typeAheadAt src ctx first then markReply .type_argument "type" pos child
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {r : Rule} {read : Nat → Reply Node}

private theorem eval_argumentStart :
    Doc.eval src.entry src.bytes call ctx pos typeArgumentStart =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok first =>
        if first.kind = .comma then .fail (.syntaxError first.span.start)
        else if typeAheadAt src ctx first then .hit () pos {} else .fail .miss := by
  rw [typeArgumentStart_result]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases hp : first.kind = .leftParen
    · have ne : first.kind ≠ .comma := by rw [hp]; decide
      simp only [ite_eq_left hp, ite_eq_right ne, groupedTypeStart_result hs hp, typeAheadAt]
    · simp only [ite_eq_right hp, typeAheadAt, typeLeadAt, Bool.false_eq_true, ↓reduceIte]

theorem eval_typeArgumentReply :
    Doc.eval src.entry src.bytes call ctx pos typeArgument = typeArgumentReply src ctx pos (call .type ctx pos) := by
  rw [typeArgument, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, eval_argumentStart (src := src),
    typeArgumentReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases hc : first.kind = .comma
    · simp only [ite_eq_left hc]; rfl
    simp only [ite_eq_right hc]
    cases typeAheadAt src ctx first with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Doc.eval_ref]
      cases call .type ctx pos <;> simp [Derivation.append]

theorem run_incremental_type_argument (d : Nat) (on : extra .type_argument = true) :
    Read.run (incremental extra) src (d + 1) .type_argument ctx pos =
      typeArgumentReply src ctx pos (Read.run (incremental extra) src d .type ctx pos) := by
  rw [Read.incremental_step (body := typeArgument) on rfl (by decide), Read.eval]
  exact eval_typeArgumentReply (src := src) (call := Read.run (incremental extra) src d)

def angleItem (src : Read.Input) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind = .comma then .hit (Node.missingType ctx pos) pos {} else read pos
  else read pos

theorem eval_angleItemReply :
    Doc.eval src.entry src.bytes call ctx pos (typeListItem (r := r)) =
      angleItem src ctx (call .type_argument ctx) pos := by
  rw [typeListItem, Doc.eval_choice, missingTypeArgument_result, Doc.eval_ref, angleItem]
  cases ctx.flags.typeProbe with
  | false => rfl
  | true =>
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal = .ok t) (hk : t.kind = .comma) :
    commaAfterReply src ctx items (Node.missingType ctx items.span.stop) items.span.stop =
      .hit (pushArray items (Node.missingType ctx items.span.stop) t.span.stop true)
        t.span.stop {tokens := [t]} := by
  simp [commaAfterReply, Read.namedCommaReply, Read.namedCommaToken, hs, hk]

end Spec.TypeScript.Full
