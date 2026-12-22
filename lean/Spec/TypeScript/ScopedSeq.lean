import Spec.TypeScript.Cost
import Spec.TypeScript.Hits

namespace Spec.TypeScript.Initial

section

variable {Out : Rule → Type} {r : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {scope : α → Scope} {a : Form Out r α} {b : Form Out r β} {x : α} {y : β}

theorem eval_scopedSeq_hit :
    eval src call ctx pos (.scopedSeq scope a b) = .hit (x, y) stop tr ↔
      ∃ q first rest, eval src call ctx pos a = .hit x q first ∧
        eval src call (ctx.enter (scope x)) q b = .hit y stop rest ∧ tr = first.append rest := by
  constructor
  · intro hit
    rw [eval] at hit
    split at hit
    · contradiction
    next v q first ha =>
      split at hit
      · contradiction
      next w p rest hb =>
        cases hit
        exact ⟨q, first, rest, ha, hb, rfl⟩
  · rintro ⟨q, first, rest, ha, hb, rfl⟩
    rw [eval, ha]
    simp only [hb]

theorem scopedSeq_requests_hit (charge : Cost.Charge) (scope : α → Scope) (b : Form Out r β)
    {q first} (hit : eval src call ctx pos a = .hit x q first) :
    Cost.requests src call charge ctx pos (.scopedSeq scope a b) =
      Cost.requests src call charge ctx pos a + Cost.requests src call charge (ctx.enter (scope x)) q b := by
  rw [Cost.requests, hit]

theorem scopedSeq_requests_fail (charge : Cost.Charge) (scope : α → Scope) (b : Form Out r β)
    {reason} (miss : eval src call ctx pos a = .fail reason) :
    Cost.requests src call charge ctx pos (.scopedSeq scope a b) =
      Cost.requests src call charge ctx pos a := by
  rw [Cost.requests, miss]
  exact Nat.add_zero _

end

namespace ScopedSeqExamples

private def modifiedName : Form (fun _ => Token) .statement ((Token × Token × Context) × Context) :=
  .seq (.scopedSeq (fun (t : Token) => .declarationHead none (t.kind == .kwAsync))
    (.name .normal .property) (.seq (.name .normal .ordinary) .context)) .context

private def test (text : String) (isAsync : Bool) : Bool :=
  let src := ascii text
  let call : Call (fun _ => Token) := fun _ _ _ => .fail .exhausted
  match eval src call (.root .ts) 0 modifiedName with
  | .fail _ => false
  | .hit ((modifier, name, inner), outer) stop tr =>
    inner.flags.asyncModifier == isAsync && outer == .root .ts && stop == text.length &&
      tr.tokens == [modifier, name] && Cost.requests src call (fun _ _ _ => 0) outer 0 modifiedName == 2

example : test "async f" true := by decide +kernel
example : test "static f" false := by decide +kernel

end ScopedSeqExamples
end Spec.TypeScript.Initial
