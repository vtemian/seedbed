import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.TypeSeriesEval

namespace Spec.TypeScript.Full

open Initial

def TypeSeries.isIntersection : TypeSeries → Bool
  | .intersection => true
  | .union => false

def constituentBoundary (s : TypeSeries) (k : TokenKind) : Bool :=
  typeOperandBoundary k || k == .bar || k == s.token

def constituentReply (src : Source) (ctx : Context) (pos : Nat)
    (s : TypeSeries) (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match scan src pos .typeDelimiter ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if constituentBoundary s t.kind then .hit (Node.missingType ctx pos) pos {} else child
  else child

theorem eval_constituentReply {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}
    {r : Rule} (s : TypeSeries) (child : Body r Node) :
    eval src call ctx pos (.choice (missingConstituent s) child) =
      constituentReply src ctx pos s (eval src call ctx pos child) := by
  rw [eval_choice, constituentReply]
  cases probe : ctx.flags.typeProbe with
  | false =>
    rw [missingConstituent_strict probe]
    rfl
  | true =>
    cases hs : scan src pos .typeDelimiter ctx.mode with
    | error => simp [missingConstituent, missingTypeAt, eval, probe, hs, choiceReply]
    | ok t =>
      by_cases boundary : (typeOperandBoundary t.kind || t.kind == .bar || t.kind == s.token) = true
      · simp only [missingConstituent, missingTypeAt, eval, probe, hs, constituentBoundary,
          ite_eq_left boundary, ↓reduceIte]
        erw [ite_eq_left boundary]
        rfl
      · simp only [missingConstituent, missingTypeAt, eval, probe, hs, constituentBoundary,
          ite_eq_right boundary, ↓reduceIte]
        erw [ite_eq_right boundary]
        rfl

end Spec.TypeScript.Full
