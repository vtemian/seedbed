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

theorem star_targets_body (st : Spec.Stubs) : (Spec.grammar st).body .star_targets =
    .choice ([starTargetsSingleAlt] ++ [starTargetsTupleAlt]) := rfl

theorem star_targets_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_targets = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_targets_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    (∀ q v, (Spec.grammar st).action src toks .star_targets p q
      (.alt 0 (.seq [.val (.node v), .empty])) = .node v) ∧
    (∀ q a items o, (Spec.grammar st).action src toks .star_targets p q
      (.alt 1 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Store (Spec.extra toks p q))) := by
  refine ⟨fun q v => ?_, fun q a items o => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starTargetsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starTargetsAction]

theorem star_targets_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_target target.parse_star_target x) :
    RawSpec st toks src .star_targets starTargetsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starTargetsBody
  refine raw_of_alt st toks src seeds .star_targets _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x starTargetsSingleFn starTargetsTupleFn _ _
      ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val starTargetsSingleAlt)
      (not_followed_alt st toks src seeds .star_targets .star_target 0 target.parse_star_target .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) pos x
        (fun q v => (star_targets_actions st _ pos.val).1 q v) _
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (star_targets_tuple_alt st toks src seeds pos x _
          (fun q a items o => (star_targets_actions st _ pos.val).2 q a items o)
          (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)))
  rw [chain_run st _ _ .star_targets pos.val [starTargetsSingleAlt] starTargetsTupleAlt
    (star_targets_not_leftRec st) (star_targets_body st) n]
  rfl

theorem parse_star_targets_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_target target.parse_star_target c) :
    RuleSpec st toks src .star_targets target.parse_star_targets b := by
  rw [parse_star_targets_eq]
  exact desc_rule_step st toks src .star_targets starTargetsBody b
    (fun c hc => star_targets_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
