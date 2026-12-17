import Proofs.Parser.AssignmentChainAlt
import Proofs.Parser.AssignmentTargetAlt
import Proofs.Parser.AssignmentAug
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def assignBody : RuleFn :=
  orElse statement.annotated_name
    (orElse statement.annotated_target (orElse statement.chained_assignment statement.augmented_assignment))

theorem assignment_full_eq : statement.assignment_full = viaDescend assignBody := by
  funext src s pos x
  unfold statement.assignment_full viaDescend assignBody orElse
  rfl

theorem assignment_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec toks src Spec.Rule.expression expression.parse_expression x)
    (hA : RuleSpec toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs x)
    (hS : RuleSpec toks src Spec.Rule.star_targets target.parse_star_targets x)
    (hP : RuleSpec toks src Spec.Rule.single_target target.parse_single_target x)
    (hT : RuleSpec toks src Spec.Rule.single_subscript_attribute_target
      target.parse_single_subscript_attribute_target x)
    (hO : AugassignSpec toks src x) :
    RawSpec toks src Spec.Rule.assignment assignBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold assignBody
  refine raw_of_alt toks src seeds .assignment _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x statement.annotated_name _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val annAlt0)
      (annotated_name_alt toks src seeds hr pos x _ (by scalar_tac) hfit he hE hA)
      (orElse_spec toks src seeds pos x statement.annotated_target _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono (specSrc src) (specToks toks) pos.val annAlt1)
        (annotated_target_alt toks src seeds hr pos x _ (by scalar_tac) hfit he hp hP hT hE hA)
        (orElse_spec toks src seeds pos x statement.chained_assignment _ _ _ ((x.val + 1) / 2 - 1) 2 _
          (cx_mono (specSrc src) (specToks toks) pos.val annAlt2)
          (chained_assignment_alt toks src seeds hr pos x _ (by scalar_tac) hfit he hp hS hA)
          (augmented_assignment_alt toks src seeds hr pos x _ (by scalar_tac) hfit he hp hP hO hA))))
  rw [chain_run _ _ .assignment pos.val [annAlt0, annAlt1, annAlt2] annAlt3 (assignment_not_leftRec)
    (assignment_body) n]
  rfl

theorem parse_assignment_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src Spec.Rule.expression expression.parse_expression c)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src Spec.Rule.star_targets target.parse_star_targets c)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src Spec.Rule.single_target target.parse_single_target c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src Spec.Rule.single_subscript_attribute_target
        target.parse_single_subscript_attribute_target c)
    (hO : ∀ c, c.val + 1 = b.val → AugassignSpec toks src c) :
    RuleSpec toks src Spec.Rule.assignment statement.parse_assignment b := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold statement.parse_assignment
  step with no_assignment_marker_spec s pos b as ⟨skip, hskip⟩
  rw [hg.1] at hskip
  split
  · rename_i h
    simp only [no_match, Std.bind_ok, WP.spec_ok]
    exact ⟨hg, Grow.refl _, trivial, trivial, hm,
      ⟨_, AssignmentBoundary.assignment_fails (specSrc src) (specToks toks) pos.val
        (by simp [specToks]; scalar_tac) (hskip h)⟩, hms⟩
  rw [assignment_full_eq]
  exact desc_rule_step toks src .assignment assignBody b (fun c hc =>
    assignment_raw_step toks src hr c (hE c hc) (hA c hc) (hS c hc) (hP c hc) (hT c hc) (hO c hc))
    seeds s pos he hfit hg hp hml hm hms

end seedbed_python.parser
