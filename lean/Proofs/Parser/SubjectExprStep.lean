import Proofs.Parser.SubjectExprItems
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def subjectBody : RuleFn := orElse subjectTupleBody expression.parse_named_expression

theorem parse_subject_expr_eq : pattern.parse_subject_expr = viaDescend subjectBody := by
  funext src s pos x
  unfold pattern.parse_subject_expr viaDescend subjectBody orElse
  rw [subject_tuple_eq]
  rfl

theorem subject_expr_body (st : Spec.Stubs) : (Spec.grammar st).body .subject_expr =
    .choice ([.seq tiItems] ++ [passAlt .named_expression]) := rfl

theorem subject_expr_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .subject_expr = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem subjectActionOne (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (y : Spec.Node) :
    (Spec.grammar st).action src toks .subject_expr p q
      (.alt 0 (.seq [.val (.node y), .tok c, .opt none])) =
      .node (.tuple [y] .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.subjectExprAction]

theorem subjectActionMany (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (y : Spec.Node)
    (zs : List Spec.Node) :
    (Spec.grammar st).action src toks .subject_expr p q
      (.alt 0 (.seq [.val (.node y), .tok c, .opt (some (.val (.nodes zs)))])) =
      .node (.tuple (y :: zs) .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.subjectExprAction]

theorem subject_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .subject_expr seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression x)
    (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x)
    (hSol : StarSolid toks src st x) :
    AltSpec st toks src seeds pos subjectTupleBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq tiItems)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .subject_expr pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold subjectTupleBody
  have hfit' : SeedsFit .star_named_expression seeds pos.val := SeedsFit.lower hfit (by decide)
  step with WP.spec_and
    (tuple_items_spec st toks src hr x f hf hS hL seeds s pos he hfit' hg hp hml hm hms)
    (tuple_items_solid st toks src hr x hS hL hSol seeds s pos he hfit' hg hp hml hm hms)
    as ⟨r1, s1, g1, g2, g5, g6, hsol⟩
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases err <;> exact g6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, g5, g6⟩
    | some inner =>
      simp only []
      obtain ⟨hq, hdisj⟩ := g6
      obtain ⟨hs0, hs1, hs2⟩ := hsol
      obtain ⟨t, vs, hev, hmv, hact⟩ : ∃ t vs, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
          tiItems [] pos.val) (.ok t inner.«end».val) ∧ MeansAll (viewOf s1) inner.value.val vs ∧
          ∀ (toks' : List Spec.Tok) (p q : Nat),
            (Spec.grammar st).action (specSrc src) toks' .subject_expr p q (.alt 0 t) =
              .node (.tuple vs .Load (Spec.extra toks' p q)) := by
        rcases hdisj with ⟨y, c, hev, hmv⟩ | ⟨y, zs, c, hev, hmv⟩
        · exact ⟨_, _, hev, hmv, fun toks' p q => subjectActionOne st toks' p q c y⟩
        · exact ⟨_, _, hev, hmv, fun toks' p q => subjectActionMany st toks' p q c y zs⟩
      step with subject_tail_spec toks hr s1 inner.value pos inner.«end» g1 hp hq hs1 vs hmv
        as ⟨r2, s2, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨hs0, hs1, hs2⟩,
          ⟨by rw [f3]; exact MemoCorrect.grow g5.1 f2.2, by rw [f3]; exact g5.2⟩, t, hev, ?_⟩
        refine ⟨_, hact _ _ _, ?_⟩
        rw [extra_range toks pos.val inner.«end».val hp hs1 hs0 hs2]
        exact hmean

theorem subject_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression x)
    (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x)
    (hSol : StarSolid toks src st x)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    RawSpec st toks src .subject_expr subjectBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold subjectBody
  refine raw_of_alt st toks src seeds .subject_expr _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x subjectTupleBody _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (.seq tiItems))
      (subject_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hS hL hSol)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .subject_expr .named_expression 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.subjectExprAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hN)))
  rw [chain_run st _ _ .subject_expr pos.val [.seq tiItems]
    (passAlt .named_expression) (subject_expr_not_leftRec st) (subject_expr_body st) n]
  rfl

theorem parse_subject_expr_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_named_expression expression.parse_star_named_expression c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions c)
    (hSol : ∀ c, c.val + 1 = b.val → StarSolid toks src st c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c) :
    RuleSpec st toks src .subject_expr pattern.parse_subject_expr b := by
  rw [parse_subject_expr_eq]
  exact desc_rule_step st toks src .subject_expr subjectBody b
    (fun c hc => subject_raw_step st toks src hr c (hS c hc) (hL c hc) (hSol c hc) (hN c hc))

end seedbed_python.parser
