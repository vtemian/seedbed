import Proofs.Parser.CompClauses
import Proofs.Parser.LambdaBase
import Proofs.Parser.LambdaHitty
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

inductive CollectsND (vw : View) : List NameDefaultPair → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsND vw [] []
  | cons {t : NameDefaultPair} {a : Spec.Node} {ov : Option Spec.Node} {ids : List NameDefaultPair}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw t.arg a → MeansO vw t.value ov → CollectsND vw ids acc →
      CollectsND vw (t :: ids) (.val (.param a ov) :: acc)

theorem CollectsND.grow {vw vw' : View} {ids : List NameDefaultPair} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsND vw ids acc) (hs : vw.Sub vw') : CollectsND vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (h1.grow hs) (h2.grow hs) ih

theorem CollectsND.means {vw : View} {ids : List NameDefaultPair} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsND vw ids acc) : MeansPairs vw ids (Spec.pairsOf acc) := by
  induction h with
  | nil => exact MeansPairs.nil _
  | cons h1 h2 _ ih =>
    simp only [Spec.pairsOf, Spec.pairOf]
    exact MeansPairs.cons ⟨h1, h2⟩ ih

def NdSeqL (toks : alloc.vec.Vec token.Token) (pos0 : Usize) (q : lambda.PairSequence) : Prop :=
  q.items.val.length + pos0.val ≤ q.«end».val ∧ q.«end».val ≤ toks.val.length

def NdRepPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (f : Nat) (pos0 : Usize) (q : lambda.PairSequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result lambda.PairSequence error.ParseError → Prop
  | .Ok q' => NdSeqL toks pos0 q' ∧ q.«end».val ≤ q'.«end».val ∧
      (q'.«end».val = q.«end».val ∨ SolidEnd toks q'.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ CollectsND (viewOf s') ids acc' ∧
        (acc' = [] → q'.«end».val = q.«end».val) ∧ (acc' ≠ [] → q.«end».val < q'.«end».val) ∧
        IterAns (StepN st src toks N) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepN st src toks N) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepN st src toks N) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

end seedbed_python.parser
