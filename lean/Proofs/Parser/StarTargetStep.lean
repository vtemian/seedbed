import Proofs.Parser.BareName
import Proofs.Parser.StarTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starred_eq' : target.starred_target = starredFn := by
  funext src s pos x
  unfold target.starred_target starredFn
  rfl

theorem star_target_raw_eq : target.star_target_raw = orElse starredFn target.parse_target_with_star_atom := by
  funext src s pos x
  unfold target.star_target_raw orElse
  rw [starred_eq']
  rfl

def starTargetBody : RuleFn := fun src s pos x => do
  let bare ← target.bare_name s pos x
  if bare then target.parse_star_atom src s pos x
  else memoBody .StarTarget src s pos x

theorem parse_star_target_eq : target.parse_star_target = viaDescend starTargetBody := by
  funext src s pos x
  unfold target.parse_star_target viaDescend starTargetBody memoBody
  rfl

theorem star_target_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .StarTarget = target.star_target_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem star_target_body : Spec.pythonGrammar.body .star_target =
    .choice ([starredAlt] ++ [passAlt .target_with_star_atom]) := rfl

theorem star_target_not_leftRec : Spec.pythonGrammar.leftRec .star_target = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_target_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .star_target target.parse_star_target x)
    (hT : RuleSpec toks src .target_with_star_atom target.parse_target_with_star_atom x) :
    RawSpec toks src .star_target target.star_target_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [star_target_raw_eq]
  refine raw_of_alt toks src seeds .star_target _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x starredFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val starredAlt)
      (starred_alt toks src seeds pos x _ hfit he hr hp (by scalar_tac) hS)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds
        .star_target .target_with_star_atom 1 _ pos x _
        (fun q v => by
          simp [grammar_action, Spec.spineAction,
            Spec.starTargetAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hT)))
  rw [chain_run _ _ .star_target pos.val [starredAlt] (passAlt .target_with_star_atom)
    (star_target_not_leftRec) (star_target_body) n]
  rfl

private theorem bare_star_target {src : List Nat} {toks : List Spec.Tok} {p : Nat}
    (hn : Spec.kindAt toks p = some .Name)
    (ht : Spec.run Spec.pythonGrammar src toks 2 [] p .t_primary = some .fail) :
    SpecAns src toks .star_target p
      (.matched (.node (.name .Store (Spec.tokSpan toks p))) (p + 1)) := by
  refine SpecAns.of_fuel (n := 4) ?_
  simp [Spec.parseRule, Spec.run_succ src toks Spec.pythonGrammar 3,
    Spec.run_succ src toks Spec.pythonGrammar 2, Spec.run_succ src toks Spec.pythonGrammar 1 [] p .star_atom,
    grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
    Spec.Body.star_target, Spec.Body.target_with_star_atom, Spec.Body.star_atom, Spec.Body.rule,
    Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes, hn, ht,
    grammar_action, Spec.spineAction, Spec.starTargetAction, Spec.targetWithStarAtomAction,
    Spec.starAtomAction, Spec.passOn, Spec.Res.outcome]

theorem parse_star_target_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .star_target target.parse_star_target c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .target_with_star_atom target.parse_target_with_star_atom c) :
    RuleSpec toks src .star_target target.parse_star_target b := by
  rw [parse_star_target_eq]
  refine desc_rule_step toks src .star_target starTargetBody b ?_
  intro c hc seeds s pos he hfit hg hp hml hm hms
  unfold starTargetBody
  step with bare_name_spec s pos c as ⟨bare, hb⟩
  split
  · obtain ⟨hx, hn, ht⟩ := hb (by assumption)
    rw [hg.1] at hn ht
    rw [parse_star_atom_eq]
    refine viaDescend_pos starAtomBody src s pos c (by scalar_tac) (fun y _ => ?_)
    unfold starAtomBody tokElse
    step with at_kind_spec s pos .Name kind_name as ⟨bb, hbb⟩
    split
    · obtain ⟨hlt, hk⟩ := hbb.mp (by assumption)
      have hkt : (toks.val[pos.val]).kind = .Name := by simp only [← hg.1]; exact hk
      step with starName_prod toks hr src s pos hp hg as ⟨r, s1, p1, p2, p3, p4⟩
      rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, hend, hid, hmv⟩
      · exact ⟨p1, p2, trivial, trivial, trivial, hbig, trivial⟩
      · refine ⟨p1, p2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
          by rw [p3]; exact hm.grow p2.2, ⟨_, ?_, hmv⟩, by rw [p3]; exact hms⟩
        · simp [hend, hkt, Spec.isLayoutKind]
        · rw [hend, ← tokSpan_spec toks pos.val hp]
          exact bare_star_target hn (bare_t_primary hn ht)
    · rename_i h
      exact False.elim (kindAt_of_not_at _ s pos.val _ hg.1 (fun h' => h (hbb.mpr h')) hn)
  · have raw := star_target_raw_step toks src hr c (hS c hc) (hT c hc)
    exact memoized_spec toks src .StarTarget target.star_target_raw star_target_dispatch_eq c raw
      seeds s pos he hfit hg hp hml hm hms

end seedbed_python.parser
