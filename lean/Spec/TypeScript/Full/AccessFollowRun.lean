import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeReplayEval
import Spec.TypeScript.Full.NamedEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def instantiationName (optional : Bool) : Reply Node → Except Failure Unit
  | .fail why => .error why.speculate
  | .hit n _ _ =>
    if optional && n.kind == .privateIdentifier then .error .miss else .ok ()

def instantiationCheck (src : Read.Input) (ctx : Context) (call : Call Value) (optional : Bool)
    (pos : Nat) : Except Failure Unit :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => .error .miss
  | .ok t =>
    if t.kind = .dot then instantiationName false (call .property_access ctx t.span.stop)
    else if optional && t.kind == .questionDot then
      instantiationName true (call .property_access ctx t.span.stop)
    else .error .miss

def rebaseCheck (pos : Nat) : Except Failure Unit → Reply Unit
  | .error why => .fail why
  | .ok _ => .hit () pos {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {r : Rule}

theorem eval_instantiationCheck (optional : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (followingProperty (r := r) optional) =
      rebaseCheck pos (instantiationCheck src ctx call optional pos) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    cases optional <;> simp [followingProperty, tok, Doc.eval, hs, instantiationCheck, rebaseCheck,
      Failure.speculate]
  | ok t =>
    by_cases dot : t.kind = .dot
    · cases hp : call .property_access ctx t.span.stop with
      | fail why =>
        cases optional <;> cases why <;>
          simp [followingProperty, tok, Doc.eval, hs, dot, hp, instantiationCheck, instantiationName,
            rebaseCheck, Failure.speculate]
      | hit => cases optional <;> simp [followingProperty, tok, Doc.eval, hs, dot, hp,
          instantiationCheck, instantiationName, rebaseCheck]
    cases optional with
    | false =>
      simp [followingProperty, tok, Doc.eval, hs, dot, instantiationCheck, rebaseCheck, Failure.speculate]
    | true =>
      by_cases question : t.kind = .questionDot
      · cases hp : call .property_access ctx t.span.stop with
        | fail why =>
          simp [followingProperty, tok, Doc.eval, hs, question, hp, instantiationCheck, instantiationName,
            rebaseCheck, Failure.speculate]
        | hit n =>
          by_cases priv : n.kind = .privateIdentifier <;>
            simp [followingProperty, tok, Doc.eval, hs, question, hp, priv, instantiationCheck,
              instantiationName, rebaseCheck, Failure.speculate]
      · simp [followingProperty, tok, Doc.eval, hs, question, dot, instantiationCheck,
          rebaseCheck, Failure.speculate]

theorem instantiationName_run (d : Nat) (question : Bool) :
    instantiationName question (Read.run (incremental extra) src d .property_access ctx pos) =
      instantiationName question (Read.run grammar src d .property_access ctx pos) := by
  rw [Read.incremental_available rfl]
  rfl

theorem instantiationName_hit (ctx : Context) (pos : Nat) (question : Bool) (x : Token) :
    instantiationName question (propertyHit ctx pos x) =
      if question && x.kind == .privateIdentifier then .error .miss else .ok () := by
  by_cases priv : x.kind = .privateIdentifier <;>
    simp [instantiationName, propertyHit, priv, Node.inContext, Node.kind]

end Spec.TypeScript.Full
