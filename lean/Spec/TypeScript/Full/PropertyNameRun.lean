import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

def propertyNameReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (computed privateName identifier : Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match propertyLiterals.find? (fun x => t.kind == x.token) with
    | some x => x.hit ctx pos t
    | none =>
      choiceReply (markReply .property_name "computed" pos computed) <|
      choiceReply (markReply .property_name "private" pos privateName) <|
      markReply .property_name "name" pos identifier

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem active_propertyLiterals (ctx : Context) :
    ∀ x ∈ propertyLiterals, x.active ctx := by
  simp only [propertyLiterals, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

theorem eval_propertyName :
    Doc.eval src.entry src.bytes call ctx pos propertyName =
      propertyNameReply src ctx pos (call .computed_name ctx pos) (call .private_name ctx pos)
        (call .property_identifier ctx pos) := by
  unfold propertyName propertyNameReply
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp only [leafChoices, propertyLiterals, List.foldr_cons, Doc.eval, Leaf.form, Form.mapWithContext, hs]
    rfl
  | ok t =>
    rw [Read.eval_leafChoices (src := src) _ (active_propertyLiterals ctx) hs]
    simp only
    cases propertyLiterals.find? (fun x => t.kind == x.token) with
    | some => rfl
    | none =>
      simp only [Doc.eval_choice, Doc.eval_tag, Doc.eval_ref]
      rfl

theorem run_incremental_property_name (d : Nat) (he : extra .property_name = true) :
    Read.run (incremental extra) src (d + 1) .property_name ctx pos =
      propertyNameReply src ctx pos (Read.run (incremental extra) src d .computed_name ctx pos)
        (Read.run (incremental extra) src d .private_name ctx pos)
        (Read.run (incremental extra) src d .property_identifier ctx pos) := by
  rw [Read.incremental_step (body := propertyName) he rfl (by decide), Read.eval]
  exact eval_propertyName (src := src) (call := Read.run (incremental extra) src d)

theorem propertyNameReply_pending {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hn : propertyLiterals.find? (fun x => t.kind == x.token) = none)
    (r : Rule) (privateName identifier : Reply Node) :
    propertyNameReply src ctx pos (.fail (.pending r)) privateName identifier =
      .fail (.pending r) := by
  simp [propertyNameReply, hs, hn, choiceReply, markReply]

end Spec.TypeScript.Full
