import Proofs.Parser.KwargsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_kwargs_eq : argument.parse_kwargs = viaDescendG argument.starred_then_double_starred := by
  funext src s pos x
  unfold argument.parse_kwargs viaDescendG
  rfl

theorem kwargs_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hS1 : RuleSpec toks src .kwarg_or_starred argument.parse_kwarg_or_starred x)
    (hS2 : RuleSpec toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred x)
    (hr : Room toks) :
    RawSpecG toks src .kwargs argument.starred_then_double_starred x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG toks src seeds .kwargs _ x pos s _ (fun n => ?_) hg hml hm hms
    (kwargs_alts toks src seeds hr x ((x.val + 1) / 2 - 1) (by scalar_tac) pos he hfit hp hS1 hS2)
  rw [chain_run _ _ .kwargs pos.val [kwargsAlt0, kwargsAlt1] kwargsAlt2 (kwargs_not_leftRec)
    (kwargs_body) n]
  rfl

theorem parse_kwargs_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS1 : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .kwarg_or_starred argument.parse_kwarg_or_starred c)
    (hS2 : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred c) :
    SpecG toks src .kwargs argument.parse_kwargs b := by
  rw [parse_kwargs_eq]
  exact desc_g_step toks src .kwargs argument.starred_then_double_starred b
    (fun c hc => kwargs_raw_step toks src c (hS1 c hc) (hS2 c hc) hr)

end seedbed_python.parser
