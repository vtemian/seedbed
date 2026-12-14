import Proofs.Parser.ArgsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def argsBody : PairFnT ArgsT := orElseG argument.positional_arguments argument.parse_kwargs

theorem parse_args_eq : argument.parse_args = viaDescendG argsBody := by
  funext src s pos x
  unfold argument.parse_args viaDescendG argsBody orElseG
  refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
  funext r
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    refine congrArg (fun k => Std.bind (argument.positional_arguments src s pos val) k) ?_
    funext p
    obtain ⟨r1, s1⟩ := p
    dsimp only [uncurry]
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
    funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue val1 => cases val1 <;> rfl

theorem args_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hr : Room toks)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression x)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hK : SpecG st toks src .kwargs argument.parse_kwargs x) :
    RawSpecG st toks src .args argsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .args _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val argsAlt0)
      (args_alt0 st toks src seeds hr pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit (by simp [rank])) (SeedsFit.lower hfit (by simp [rank]))
        (SeedsFit.lower hfit (by simp [rank])) (SeedsFit.lower hfit (by simp [rank])) hT hA hE hK)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (pass_altG st toks src seeds .args .kwargs 1 argument.parse_kwargs pos x _
          (fun q v => (args_action st _ _ _).2.2 v) (SeedsFit.lower hfit (by simp [rank])) he hp
          (by scalar_tac) hK)))
  rw [chain_run st _ _ .args pos.val [argsAlt0] argsAlt1 (args_not_leftRec st) (args_body st) n]
  rfl

theorem parse_args_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .starred_expression argument.parse_starred_expression c)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .assignment_expression expression.parse_assignment_expression c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hK : ∀ c, c.val + 1 = b.val → SpecG st toks src .kwargs argument.parse_kwargs c) :
    SpecG st toks src .args argument.parse_args b := by
  rw [parse_args_eq]
  exact desc_g_step st toks src .args argsBody b
    (fun c hc => args_raw_step st toks src c hr (hT c hc) (hA c hc) (hE c hc) (hK c hc))

end seedbed_python.parser
