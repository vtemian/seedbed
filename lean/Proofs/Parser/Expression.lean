import Proofs.Parser.Cond
import Proofs.Parser.PrimaryExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem expression_actions (toks : List Spec.Tok) :
    (∀ p q k1 k2 a b c, Spec.pythonGrammar.action src toks .expression p q
      (.alt 0 (.seq [.val (.node a), .tok k1, .val (.node b), .tok k2, .val (.node c)])) =
        .node (.ifExp b a c (Spec.extra toks p q))) ∧
    (∀ p q i v, 1 ≤ i → i ≤ 2 → Spec.pythonGrammar.action src toks .expression p q
      (.alt i (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q k1 k2 a b c => ?_, fun p q i v h1 h2 => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.expressionAction]
  · have : i = 1 ∨ i = 2 := by scalar_tac
    rcases this with rfl | rfl <;>
      simp [grammar_action, Spec.spineAction, Spec.expressionAction,
        Spec.passOn]

private abbrev exprChain (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :=
  (cx src toks p n condAlt).bind (chooseNext 0
    ((cx src toks p n (passAlt .disjunction)).bind (chooseNext 1
      ((cx src toks p n (passAlt .lambdef)).bind (chooseNext 2 (some .fail))))))

private def CondPost (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    match r with
    | .Ok none =>
      Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n condAlt) .fail ∧
      Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n (passAlt .disjunction)) .fail
    | _ => Agree (exprChain (specSrc src) (specToks toks) pos.val) f
        (ActQ (specSrc src) (specToks toks) .expression pos.val (viewOf s')) (viewOf s').Big r

private theorem cond_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .expression seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hB : RuleSpec toks src .disjunction expression.conditional_body y)
    (hD : RuleSpec toks src .disjunction expression.parse_disjunction y)
    (hE : RuleSpec toks src .expression expression.parse_expression y) :
    ∀ s, Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      condBody src s pos y ⦃ r s' => CondPost toks src seeds pos f s r s' ⦄ := by
  intro s hg hml hm hms
  unfold condBody
  step with hB seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le _ _ .disjunction _ _ hf _ g6) (Q := fun _ _ => True)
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
      refine ⟨g1, g2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
      cases e <;> exact exit_ref _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      obtain ⟨i, hi⟩ := hAA
      refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ⟨i, fun n hn => ?_⟩, ⟨i, fun n hn => ?_⟩⟩
      · simp only [condAlt, cx_seq, SQ_ref, hi n hn]
        rfl
      · simp only [passX, hi n hn]
        rfl
    | some body =>
      simp only []
      obtain ⟨bv, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hpass : ∀ {s' : Parser}, Grow s1 s' →
          Agree (fun n => cx (specSrc src) (specToks toks) pos.val n condAlt) f
            (fun _ _ => True) (viewOf s').Big (.Ok none) →
          Agree (exprChain (specSrc src) (specToks toks) pos.val) f
            (ActQ (specSrc src) (specToks toks) .expression pos.val (viewOf s')) (viewOf s').Big
            (.Ok (some body)) := by
        intro s' hs hfail
        refine agree_next (cx_mono _ _ _ _) hfail (agree_first ?_ (by simp))
        refine ⟨.seq [.val (.node bv)], ?_, ⟨bv, (expression_actions _).2 _ _ 1 _ (by decide)
          (by decide), hmv.grow hs.2⟩⟩
        simp only [passX]
        exact eventually_bind hev (eventually_const (fun _ => rfl))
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
        have hBB := agree_of_agrees (agrees_fuel_le _ _ .disjunction _ _ hf _ k6) (Q := fun _ _ => True)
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
            refine ⟨k1, g2.trans k2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
            cases e <;> exact lift_ref_tok _ _ _ _ _ _ _ _ _ _ hev hk'
              (exit_ref _ _ _ _ _ _ hBB (by simp [resErr]))
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            simp only [WP.spec_ok]
            exact ⟨k1, g2.trans k2, g3.mono k2, g4, ⟨k5, k7⟩,
              hpass k2 (lift_ref_tok _ _ _ _ _ _ _ _ _ _ hev hk' (exit_ref _ _ _ _ _ _ hBB (by simp)))⟩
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
              have hCC := agree_of_agrees (agrees_fuel_le _ _ .expression _ _ hf _ m6) (Q := fun _ _ => True)
                (fun _ _ _ => trivial)
              have hlift : ∀ {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {r},
                  Agree (fun n => SQ (specSrc src) (specToks toks) n [.ref .expression]
                    ([] ++ [.val (.node bv), .tok body.«end».val] ++ [.val (.node tv), .tok test.«end».val])
                    (test.«end».val + 1)) f Q L r →
                  Agree (fun n => cx (specSrc src) (specToks toks) pos.val n condAlt) f Q L r :=
                fun h => lift_ref_tok _ _ _ _ _ _ _ _ _ _ hev hk'
                  (lift_ref_tok _ _ _ _ _ _ _ _ _ _ hev2 hk2' h)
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
                  refine ⟨m1, g2.trans (k2.trans m2), trivial, trivial, trivial, agree_first ?_ (by simp)⟩
                  cases e <;> exact hlift (exit_ref _ _ _ _ _ _ hCC (by simp [resErr]))
              | Continue val3 =>
                simp only [unbranch] at hcf3
                subst hcf3
                cases val3 with
                | none =>
                  simp only []
                  simp only [WP.spec_ok]
                  exact ⟨m1, g2.trans (k2.trans m2), g3.mono (k2.trans m2), g4, ⟨m5, m7⟩,
                    hpass (k2.trans m2) (hlift (exit_ref _ _ _ _ _ _ hCC (by simp)))⟩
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
                      agree_first ?_ (by simp)⟩
                    refine ⟨.seq [.val (.node bv), .tok body.«end».val, .val (.node tv), .tok test.«end».val,
                        .val (.node ov)], ?_,
                      ⟨.ifExp tv bv ov (Spec.extra (specToks toks) pos.val orelse.«end».val),
                        (expression_actions _).1 _ _ _ _ _ _ _, ?_⟩⟩
                    · refine lift_ref_tok_ev _ _ _ _ _ _ _ _ _ hev hk' (lift_ref_tok_ev _ _ _ _ _ _ _ _ _
                        hev2 hk2' ?_)
                      simp only [SQ_ref]
                      exact eventually_bind (ev_run hsc) (eventually_const (fun n => rfl))
                    · rw [extra_range toks pos.val orelse.«end».val hpl hel hs0 hs2, hn]
                      exact ifexp_means (viewOf s3) _ _ _ _ _ _ _ _ hid ((hmt.grow m2.2))
                        (((hmv.grow k2.2).grow m2.2)) hmo
            · rename_i hb'
              simp only [WP.spec_ok]
              exact ⟨k1, g2.trans k2, g3.mono k2, g4, ⟨k5, k7⟩,
                hpass k2 (lift_ref_tok_ev _ _ _ _ _ _ _ _ _ hev hk'
                  (lift_ref_no _ _ _ _ _ _ _ _ _ hev2
                    (kindAt_of_not_at _ s2 test.«end».val .KwElse k1.1 (fun h => hb' (hb2.mpr h)))))⟩
      · rename_i hb
        simp only [WP.spec_ok]
        exact ⟨g1, g2, g3, g4, ⟨g5, g7⟩, hpass (Grow.refl _)
          (lift_ref_no _ _ _ _ _ _ _ _ _ hev
            (kindAt_of_not_at _ s1 body.«end».val .KwIf g1.1 (fun h => hb (hb1.mpr h))))⟩

theorem parse_expression_eq : expression.parse_expression = viaDescend (memoBody .Expression) := by
  funext src s pos x
  unfold expression.parse_expression viaDescend memoBody
  rfl

theorem expression_full_eq :
    expression.expression_full = orElse (viaDescend condBody) expression.parse_lambdef := by
  funext src s pos x
  unfold expression.expression_full orElse
  rw [conditional_eq]
  rfl

theorem expression_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Expression = expression.expression_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem expression_body : Spec.pythonGrammar.body .expression =
    .choice ([condAlt, passAlt .disjunction] ++ [passAlt .lambdef]) := rfl

theorem expression_not_leftRec : Spec.pythonGrammar.leftRec .expression = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem expression_full_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : ∀ c, c.val + 1 = x.val → RuleSpec toks src .expression expression.parse_expression c)
    (hD2 : ∀ c, c.val + 1 = x.val → RuleSpec toks src .disjunction expression.parse_disjunction c)
    (hB : ∀ c, c.val + 1 = x.val → RuleSpec toks src .disjunction expression.conditional_body c)
    (hL : RuleSpec toks src .lambdef expression.parse_lambdef x) :
    RawSpec toks src .expression expression.expression_full x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [expression_full_eq]
  by_cases hx : x.val = 0
  · exact raw_zero toks src seeds _ _ x pos s hx hg
      (orElse_zero _ _ src s pos x (viaDescend_zero _ src s pos x hx))
  · let f := (x.val + 1) / 2 - 1
    refine raw_of_alt toks src seeds .expression _ x pos s
      (exprChain (specSrc src) (specToks toks) pos.val) (fun n => ?_) hg hml hm hms ?_
    · rw [chain_run _ _ .expression pos.val [condAlt, passAlt .disjunction] (passAlt .lambdef)
        (expression_not_leftRec) (expression_body) n]
      rfl
    intro st hg' hml' hm' hms'
    have hcond : viaDescend condBody src st pos x ⦃ r st' => CondPost toks src seeds pos f st r st' ⦄ :=
      viaDescend_pos _ src st pos x (by scalar_tac) (fun y hy =>
        cond_alt toks src seeds pos y f (by unfold f; scalar_tac) hfit he hr hp
          (hB y hy)
          (hD2 y hy) (hE y hy) st hg' hml' hm' hms')
    unfold orElse
    step with hcond as ⟨r1, s1, ha⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨a1, a2, trivial, trivial, trivial, a6⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | some hit =>
        simp only [WP.spec_ok]
        exact ⟨a1, a2, a3, a4, a5, a6⟩
      | none =>
        simp only []
        have hlam := last_spec toks src seeds pos x expression.parse_lambdef _ f 2 _
          (pass_alt toks src seeds .expression .lambdef 2 _ pos x f
            (fun q v => (expression_actions _).2 pos.val q 2 v (by decide) (by decide))
            (SeedsFit.lower hfit (by decide)) he hp (by unfold f; scalar_tac) hL)
        step with hlam s1 a1 (by rw [a2.1]; exact hml') a5.1 a5.2 as ⟨r2, s2, h2⟩
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
        exact ⟨b1, a2.trans b2, b3, b4, b5, agree_next (cx_mono _ _ _ _) a6.1
          (agree_next (cx_mono _ _ _ _) a6.2 b6)⟩

theorem expression_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (hF : RawSpec toks src .expression expression.expression_full x)
    (hP : ∀ c, c.val + 14 = x.val → RuleSpec toks src .primary expression.parse_primary c) :
    RawSpec toks src .expression expression.expression_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold expression.expression_raw
  step as ⟨c, hc⟩
  split
  · have hk := hc (by assumption)
    rw [hg.1] at hk
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    refine ⟨hg, Grow.refl _, trivial, trivial, hm, ?_, hms⟩
    refine ⟨rank .expression + 1, fun n hn => ?_⟩
    rw [Spec.parseRule, ExprStart.run_fail _ _ _ hk n [] (by intro a ha; contradiction)
      .expression rfl hn]
    rfl
  step as ⟨b, hb⟩
  split
  · obtain ⟨hx, hk⟩ := hb (by assumption)
    rw [hg.1] at hk
    step as ⟨i, hi⟩
    step with hP i (by scalar_tac) seeds s pos he (hfit.lower (by decide)) hg hp hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
        exact ⟨g1, g2, trivial, trivial, trivial, PrimaryExpression.error (by scalar_tac) hk g6, trivial⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      have fallback : expression.expression_full src s1 pos x ⦃ r s' =>
          RulePost toks src seeds .expression pos ((x.val + 1) / 2) s r s' ⦄ := by
        refine WP.spec_mono (hF seeds s1 pos he hfit g1 hp (by rw [g2.1]; exact hml) g5 g7) ?_
        rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
        exact ⟨a1, g2.trans a2, a3, a4, a5, a6, a7⟩
      cases val with
      | none => exact fallback
      | some hit =>
        simp only []
        step as ⟨d, hd⟩
        split
        · have hs := hd (by assumption)
          rw [g1.1] at hs
          obtain ⟨v, hv, hm⟩ := g6
          simp only [WP.spec_ok]
          exact ⟨g1, g2, g3, g4, g5, ⟨v, PrimaryExpression.pass hk hs hv, hm⟩, g7⟩
        · exact fallback
  · exact hF seeds s pos he hfit hg hp hml hm hms

theorem parse_expression_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 2 = b.val → RuleSpec toks src .expression expression.parse_expression c)
    (hD2 : ∀ c, c.val + 2 = b.val → RuleSpec toks src .disjunction expression.parse_disjunction c)
    (hB : ∀ c, c.val + 2 = b.val → RuleSpec toks src .disjunction expression.conditional_body c)
    (hL : ∀ c, c.val + 1 = b.val → RuleSpec toks src .lambdef expression.parse_lambdef c)
    (hP : ∀ c, c.val + 15 = b.val → RuleSpec toks src .primary expression.parse_primary c) :
    RuleSpec toks src .expression expression.parse_expression b := by
  rw [parse_expression_eq]
  exact memo_rule_step toks src .Expression expression.expression_raw expression_dispatch_eq b
    (fun c hc => expression_raw_step toks src c
      (expression_full_step toks src hr c (fun d hd => hE d (by scalar_tac))
        (fun d hd => hD2 d (by scalar_tac)) (fun d hd => hB d (by scalar_tac)) (hL c hc))
      (fun d hd => hP d (by scalar_tac)))

end seedbed_python.parser
