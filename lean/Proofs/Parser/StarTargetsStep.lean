import Proofs.Parser.StarTargetsTuple
import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starTargetsSingleAlt : Spec.Peg Spec.Rule := .seq [.ref .star_target, .notAhead (.tok .Comma)]

def starTargetsSingleFn : RuleFn := notFollowedFn .Comma target.parse_star_target

def starTargetsBody : RuleFn := orElse starTargetsSingleFn starTargetsTupleFn

theorem parse_star_targets_eq : target.parse_star_targets = viaDescend starTargetsBody := by
  funext src s pos x
  unfold target.parse_star_targets viaDescend starTargetsBody orElse starTargetsSingleFn
    starTargetsTupleFn notFollowedFn target.single_star_target
  rfl

theorem star_targets_body : Spec.pythonGrammar.body .star_targets =
    .choice ([starTargetsSingleAlt] ++ [starTargetsTupleAlt]) := rfl

theorem star_targets_not_leftRec :
    Spec.pythonGrammar.leftRec .star_targets = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_targets_actions (toks : List Spec.Tok) (p : Nat) :
    (∀ q v, Spec.pythonGrammar.action src toks .star_targets p q
      (.alt 0 (.seq [.val (.node v), .empty])) = .node v) ∧
    (∀ q a items o, Spec.pythonGrammar.action src toks .star_targets p q
      (.alt 1 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Store (Spec.extra toks p q))) := by
  refine ⟨fun q v => ?_, fun q a items o => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.starTargetsAction]
  · simp [grammar_action, Spec.spineAction, Spec.starTargetsAction]

theorem star_targets_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .star_target target.parse_star_target x) :
    RawSpec toks src .star_targets starTargetsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starTargetsBody
  refine raw_of_alt toks src seeds .star_targets _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x starTargetsSingleFn starTargetsTupleFn _ _
      ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val starTargetsSingleAlt)
      (not_followed_alt toks src seeds .star_targets .star_target 0 target.parse_star_target .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) pos x
        (fun q v => (star_targets_actions _ pos.val).1 q v) _
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)
      (last_spec toks src seeds pos x _ _ _ 1 _
        (star_targets_tuple_alt toks src seeds pos x _
          (fun q a items o => (star_targets_actions _ pos.val).2 q a items o)
          (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)))
  rw [chain_run _ _ .star_targets pos.val [starTargetsSingleAlt] starTargetsTupleAlt
    (star_targets_not_leftRec) (star_targets_body) n]
  rfl

theorem parse_star_targets_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_target target.parse_star_target c) :
    RuleSpec toks src .star_targets target.parse_star_targets b := by
  rw [parse_star_targets_eq]
  exact desc_rule_step toks src .star_targets starTargetsBody b
    (fun c hc => star_targets_raw_step toks src hr c (hS c hc))

end seedbed_python.parser
