import Spec.TypeScript.JSDocHintSegment
import Spec.TypeScript.Full.JSDocTypedRun

namespace Spec.TypeScript.Full.Read

open Initial

def StableReply {α : Type} (src : Source) (mode : Mode) (a : Reply α) : Prop :=
  ∀ v p tr, a = .hit v p tr → ∀ t ∈ tr.tokens, Doc.Stable src mode t

theorem StableReply.choice {α : Type} {src : Source} {mode : Mode} {a b : Reply α}
    (first : StableReply src mode a) (second : StableReply src mode b) :
    StableReply src mode (choiceReply a b) := by
  cases a with
  | fail why => cases why <;> first | exact second | exact first
  | hit => exact first

theorem StableReply.mark {α : Type} {src : Source} {mode : Mode} {a : Reply α}
    (first : StableReply src mode a) (owner : Rule) (label : String) (pos : Nat) :
    StableReply src mode (markReply owner label pos a) := by
  intro v p tr hit
  cases a with
  | fail => contradiction
  | hit v q tr =>
    cases hit
    exact first v p tr rfl

theorem logical_entered {Out : Rule → Type} (g : Grammar Out) (src : Input) (p d : Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    Doc.LogicalSafe src.bytes ctx.mode pos (run g (src.entered p) d r ctx pos) := by
  obtain ⟨entry, eq⟩ : ∃ start, jsdocEntry src.entry .jsdoc_parameter_type p = some start := by
    cases src.entry <;> exact ⟨_, rfl⟩
  rw [Input.entered, eq, run_some]
  exact Doc.run_logical (JavaScript.specialize src.language g) src.bytes d (some entry) r ctx pos

theorem stable_entered {Out : Rule → Type} (g : Grammar Out) (src : Input) (p d : Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    StableReply src.bytes ctx.mode (run g (src.entered p) d r ctx pos) :=
  fun v q tr h => (logical_entered g src p d r ctx pos v q tr h).stable

theorem stable_typed (g : Grammar Value) (src : Input) (ctx : Context) (p d : Nat) :
    StableReply src.bytes ctx.mode
      (bindReply (jsdocCore (src.entered p) ctx p (run g (src.entered p) d))
        (jsdocEqual (src.entered p) ctx)) := by
  rw [← eval_jsdocTypedParameter]
  intro v q tr hit
  exact (Doc.logical_eval (logical_entered g src p d) jsdocTypedParameter ctx p v q tr hit).stable

end Spec.TypeScript.Full.Read
