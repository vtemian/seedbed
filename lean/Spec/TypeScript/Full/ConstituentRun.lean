import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.TypeSeriesEval

namespace Spec.TypeScript.Full

open Initial

def TypeSeries.isIntersection : TypeSeries → Bool
  | .intersection => true
  | .union => false

def constituentBoundary (s : TypeSeries) (k : TokenKind) : Bool :=
  typeOperandBoundary k || k == .bar || k == s.token

def constituentReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (s : TypeSeries) (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | .error e => .fail (.lexical e)
    | .ok t => if constituentBoundary s t.kind then .hit (Node.missingType ctx pos) pos {} else child
  else child

theorem eval_constituentReply {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
    {r : Rule} (s : TypeSeries) (child : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (.choice (missingConstituent s) child) =
      constituentReply src ctx pos s (Doc.eval src.entry src.bytes call ctx pos child) := by
  rw [Doc.eval_choice, constituentReply]
  cases probe : ctx.flags.typeProbe with
  | false =>
    rw [missingConstituent_strict probe]
    rfl
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | error => simp [missingConstituent, missingTypeAt, Doc.eval, probe, hs, choiceReply]
    | ok t =>
      by_cases boundary : (typeOperandBoundary t.kind || t.kind == .bar || t.kind == s.token) = true
      · simp only [missingConstituent, missingTypeAt, Doc.eval, probe, hs, constituentBoundary,
          ite_eq_left boundary, ↓reduceIte]
        erw [ite_eq_left boundary]
        rfl
      · simp only [missingConstituent, missingTypeAt, Doc.eval, probe, hs, constituentBoundary,
          ite_eq_right boundary, ↓reduceIte]
        erw [ite_eq_right boundary]
        rfl

end Spec.TypeScript.Full
