import Proofs.Parser.LambdaMaybeDefault
import Proofs.Parser.PrimaryCall
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def maybeAlt (follow : lambda.Follow) : Spec.Peg Spec.Rule :=
  .seq [.ref .lambda_param, .opt (.ref .default), followPeg follow]

theorem maybe_first_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : lambda.Follow) (pos : Nat) :
    (fun n => cx st (specSrc src) (specToks toks) pos n (maybeAlt follow)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos .lambda_param).bind
        (kont st (specSrc src) (specToks toks) n [.opt (.ref .default), followPeg follow] []) := by
  funext n
  show SQ st _ _ n _ [] pos = _
  rw [SQ_ref]

theorem maybe_second_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : lambda.Follow) (e : Nat) (v : Spec.Node) :
    (fun n => kont st (specSrc src) (specToks toks) n [.opt (.ref .default), followPeg follow] []
      (resOf (.matched (.node v) e))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e .default).bind
        (optKR st (specSrc src) (specToks toks) n [followPeg follow] ([] ++ [.val (.node v)]) e) := by
  funext n
  simp only [resOf, kont]
  rw [sq_opt_ref]

theorem opk_err {T : Type} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (N : Spec.Rule) (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (hK : ∀ n, K n .error = some .error)
    {Q : Spec.PTree Spec.Value → Hit T → Prop} [Hitty T]
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    AgreeG (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind (K n))
      f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simpa [resOf] using hK n))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

end seedbed_python.parser
