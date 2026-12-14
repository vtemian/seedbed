import Proofs.Parser.Cond
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem expression_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q k1 k2 a b c, (Spec.grammar st).action src toks .expression p q
      (.alt 0 (.seq [.val (.node a), .tok k1, .val (.node b), .tok k2, .val (.node c)])) =
        .node (.ifExp b a c (Spec.extra toks p q))) ∧
    (∀ p q i v, 1 ≤ i → i ≤ 2 → (Spec.grammar st).action src toks .expression p q
      (.alt i (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q k1 k2 a b c => ?_, fun p q i v h1 h2 => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.expressionAction]
  · have : i = 1 ∨ i = 2 := by scalar_tac
    rcases this with rfl | rfl <;>
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.expressionAction,
        Spec.passOn]

theorem cond_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .expression seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos condBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n condAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .expression pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold condBody
  step with hD seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .disjunction _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some body =>
      simp only []
      obtain ⟨bv, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      step with at_extra_spec s1 body.«end» .KwIf (Or.inr (Or.inl rfl)) as ⟨b1, hb1⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hb1.mp hb
        have hk' := kindAt_of_at _ s1 body.«end».val .KwIf g1.1 hlt hk
        have hnext := next_lt_at he g1.1 hlt hk (ExtraKind.ne_eof (Or.inr (Or.inl rfl)))
        step as ⟨i1, hi1⟩
        step with hD seeds s1 i1 he (SeedsFit.later hfit (by have := g3.1; scalar_tac)) g1
          (by rw [hi1]; exact hnext) (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h2
        rw [hi1] at k6
        have hBB := agree_of_agrees (agrees_fuel_le st _ _ .disjunction _ _ hf _ k6) (Q := fun _ _ => True)
          (fun _ _ _ => trivial)
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            subst_vars
            refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
            cases e <;> exact lift_ref_tok st _ _ _ _ _ _ _ _ _ _ hev hk'
              (exit_ref st _ _ _ _ _ _ hBB (by simp [resErr]))
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨k1, g2.trans k2, trivial, trivial, ⟨k5, k7⟩,
              lift_ref_tok st _ _ _ _ _ _ _ _ _ _ hev hk' (exit_ref st _ _ _ _ _ _ hBB (by simp))⟩
          | some test =>
            simp only []
            obtain ⟨tv, hsb, hmt⟩ := k6
            have hev2 := ev_run hsb
            step with at_extra_spec s2 test.«end» .KwElse (Or.inr (Or.inr rfl)) as ⟨b2, hb2⟩
            split
            · rename_i hb'
              obtain ⟨hlt', hk2⟩ := hb2.mp hb'
              have hk2' := kindAt_of_at _ s2 test.«end».val .KwElse k1.1 hlt' hk2
              have hnext2 := next_lt_at he k1.1 hlt' hk2 (ExtraKind.ne_eof (Or.inr (Or.inr rfl)))
              step as ⟨i2, hi2⟩
              step with hE seeds s2 i2 he (SeedsFit.later hfit (by have := g3.1; have := k3.1; scalar_tac)) k1
                (by rw [hi2]; exact hnext2) (by rw [k2.1, g2.1]; exact hml) k5 k7 as ⟨r3, s3, h3⟩
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := h3
              rw [hi2] at m6
              have hCC := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ m6) (Q := fun _ _ => True)
                (fun _ _ _ => trivial)
              have hlift : ∀ {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {r},
                  Agree (fun n => SQ st (specSrc src) (specToks toks) n [.ref .expression]
                    ([] ++ [.val (.node bv), .tok body.«end».val] ++ [.val (.node tv), .tok test.«end».val])
                    (test.«end».val + 1)) f Q L r →
                  Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n condAlt) f Q L r :=
                fun h => lift_ref_tok st _ _ _ _ _ _ _ _ _ _ hev hk'
                  (lift_ref_tok st _ _ _ _ _ _ _ _ _ _ hev2 hk2' h)
              step as ⟨cf3, hcf3⟩
              cases cf3 with
              | Break residual =>
                cases residual with
                | Ok y => exact nomatch y
                | Err e =>
                  simp only [unbranch] at hcf3
                  subst hcf3
                  step*
                  subst_vars
                  refine ⟨m1, g2.trans (k2.trans m2), trivial, trivial, trivial, ?_⟩
                  cases e <;> exact hlift (exit_ref st _ _ _ _ _ _ hCC (by simp [resErr]))
              | Continue val3 =>
                simp only [unbranch] at hcf3
                subst hcf3
                cases val3 with
                | none =>
                  simp only []
                  step*
                  obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
                  exact ⟨m1, g2.trans (k2.trans m2), trivial, trivial, ⟨m5, m7⟩,
                    hlift (exit_ref st _ _ _ _ _ _ hCC (by simp))⟩
                | some orelse =>
                  simp only []
                  have hlt2 : pos.val < orelse.«end».val := by
                    have := g3.1; have := k3.1; have := m3.1; scalar_tac
                  step with finish_range toks s3 (.Expr (.IfExp test.value body.value orelse.value)) pos
                    orelse.«end» m1 hr hlt2 m3.2.1 as ⟨r4, s4, f1, f2, f3, f4⟩
                  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
                  · exact ⟨f1, g2.trans (k2.trans (m2.trans f2)), trivial, trivial, trivial, hlen⟩
                  · obtain ⟨ov, hsc, hmo⟩ := m6
                    obtain ⟨hs0, hs1, hs2⟩ := m4
                    refine ⟨f1, g2.trans (k2.trans (m2.trans f2)),
                      ⟨by scalar_tac, m3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
                      ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow m5 f2.2, by rw [f3]; exact m7⟩,
                      .seq [.val (.node bv), .tok body.«end».val, .val (.node tv), .tok test.«end».val,
                        .val (.node ov)], ?_,
                      ⟨.ifExp tv bv ov (Spec.extra (specToks toks) pos.val orelse.«end».val),
                        (expression_actions st _).1 _ _ _ _ _ _ _, ?_⟩⟩
                    · refine lift_ref_tok_ev st _ _ _ _ _ _ _ _ _ hev hk' (lift_ref_tok_ev st _ _ _ _ _ _ _ _ _
                        hev2 hk2' ?_)
                      simp only [SQ_ref]
                      exact eventually_bind (ev_run hsc) (eventually_const (fun n => rfl))
                    · rw [extra_range toks pos.val orelse.«end».val hpl hel hs0 hs2, hn]
                      exact ifexp_means (viewOf s3) _ _ _ _ _ _ _ _ hid ((hmt.grow m2.2))
                        (((hmv.grow k2.2).grow m2.2)) hmo
            · rename_i hb'
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              exact ⟨k1, g2.trans k2, trivial, trivial, ⟨k5, k7⟩,
                lift_ref_tok_ev st _ _ _ _ _ _ _ _ _ hev hk'
                  (lift_ref_no st _ _ _ _ _ _ _ _ _ hev2
                    (kindAt_of_not_at _ s2 test.«end».val .KwElse k1.1 (fun h => hb' (hb2.mpr h))))⟩
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_no st _ _ _ _ _ _ _ _ _ hev
          (kindAt_of_not_at _ s1 body.«end».val .KwIf g1.1 (fun h => hb (hb1.mpr h)))⟩

def exprRest : RuleFn := orElse expression.parse_disjunction expression.parse_lambdef

theorem parse_expression_eq : expression.parse_expression = viaDescend (memoBody .Expression) := by
  funext src s pos x
  unfold expression.parse_expression viaDescend memoBody
  rfl

theorem expression_raw_eq :
    expression.expression_raw = orElse (viaDescend condBody) exprRest := by
  funext src s pos x
  unfold expression.expression_raw orElse exprRest
  rw [conditional_eq]
  rfl

theorem expression_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Expression = expression.expression_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem expression_body (st : Spec.Stubs) : (Spec.grammar st).body .expression =
    .choice ([condAlt, passAlt .disjunction] ++ [passAlt .lambdef]) := rfl

theorem expression_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .expression = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem expression_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : ∀ c, c.val + 1 = x.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hD2 : ∀ c, c.val + 1 = x.val → RuleSpec st toks src .disjunction expression.parse_disjunction c)
    (hD1 : RuleSpec st toks src .disjunction expression.parse_disjunction x)
    (hL : RuleSpec st toks src .lambdef expression.parse_lambdef x) :
    RawSpec st toks src .expression expression.expression_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [expression_raw_eq]
  by_cases hx : x.val = 0
  · exact raw_zero st toks src seeds _ _ x pos s hx hg
      (orElse_zero _ _ src s pos x (viaDescend_zero _ src s pos x hx))
  · refine raw_of_alt st toks src seeds .expression _ x pos s _ (fun n => ?_) hg hml hm hms
      (orElse_spec st toks src seeds pos x (viaDescend condBody) _ _ _ ((x.val + 1) / 2 - 1) 0 _
        (cx_mono st (specSrc src) (specToks toks) pos.val condAlt)
        (fun s' hg' hml' hm' hms' => viaDescend_pos _ src s' pos x (by scalar_tac) (fun y hy =>
          cond_alt st toks src seeds pos y _ (by scalar_tac) hfit he hr hp (hD2 y hy) (hE y hy)
            s' hg' hml' hm' hms'))
        (orElse_spec st toks src seeds pos x expression.parse_disjunction _ _ _ ((x.val + 1) / 2 - 1) 1 _
          (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .disjunction))
          (pass_alt st toks src seeds .expression .disjunction 1 _ pos x _
            (fun q v => (expression_actions st _).2 pos.val q 1 v (by scalar_tac) (by scalar_tac))
            (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hD1)
          (last_spec st toks src seeds pos x _ _ _ 2 _ (pass_alt st toks src seeds
            .expression .lambdef 2 _ pos x _
            (fun q v => (expression_actions st _).2 pos.val q 2 v (by scalar_tac) (by scalar_tac))
            (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hL))))
    rw [chain_run st _ _ .expression pos.val [condAlt, passAlt .disjunction] (passAlt .lambdef)
      (expression_not_leftRec st) (expression_body st) n]
    rfl

theorem parse_expression_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 2 = b.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hD2 : ∀ c, c.val + 2 = b.val → RuleSpec st toks src .disjunction expression.parse_disjunction c)
    (hD1 : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .disjunction expression.parse_disjunction c)
    (hL : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .lambdef expression.parse_lambdef c) :
    RuleSpec st toks src .expression expression.parse_expression b := by
  rw [parse_expression_eq]
  exact memo_rule_step st toks src .Expression expression.expression_raw expression_dispatch_eq b
    (fun c hc => expression_raw_step st toks src hr c (fun d hd => hE d (by scalar_tac))
      (fun d hd => hD2 d (by scalar_tac)) (hD1 c hc) (hL c hc))

end seedbed_python.parser
