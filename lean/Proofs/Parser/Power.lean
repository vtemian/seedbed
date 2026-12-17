import Proofs.Parser.Inversion
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def seqK (src : List Nat) (toks : List Spec.Tok) (op : token.TokenKind) (N : Spec.Rule)
    (n : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q =>
    if Spec.kindAt toks q = some op then
      (Spec.run Spec.pythonGrammar src toks n [] (q + 1) N).bind (tailRes (fun tr => .seq [t, .tok q, tr]))
    else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem binX_eq (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (R N : Spec.Rule)
    (op : token.TokenKind) :
    cx src toks p n (binAlt R N op) =
      (Spec.run Spec.pythonGrammar src toks n [] p R).bind (seqK src toks op N n) := by
  simp only [cx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    by_cases hk : Spec.kindAt toks q = some op
    · simp [seqK, hk, Spec.Peg.isCut]
      congr 1
    · simp [seqK, hk, Spec.Peg.isCut]
  | fail => simp [seqK]
  | cutFail => simp [seqK]
  | error => simp [seqK]

def powerBody : RuleFn := expression.power_operator

theorem parse_power_eq : expression.parse_power = viaDescend powerBody := by
  funext src s pos x
  unfold expression.parse_power viaDescend powerBody
  rfl

theorem power_body : Spec.pythonGrammar.body .power =
    .choice ([binAlt .await_primary .factor .DoubleStar] ++ [passAlt .await_primary]) := rfl

theorem power_not_leftRec : Spec.pythonGrammar.leftRec .power = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem power_actions (toks : List Spec.Tok) :
    (∀ p q k l r, Spec.pythonGrammar.action src toks .power p q (.alt 0 (.seq [.val (.node l), .tok k, .val (.node r)])) =
      .node (.binOp l .Pow r (Spec.extra toks p q))) ∧
    (∀ p q v, Spec.pythonGrammar.action src toks .power p q (.alt 1 (.seq [.val (.node v)])) = .node v) :=
  ⟨fun p q k l r => action_bin toks .power [.Pow] (fun _ _ _ _ _ => rfl) p q k 0 .Pow l r rfl,
    fun p q v => action_pass toks .power [.Pow] (fun _ _ _ _ _ => rfl) p q 1 v rfl⟩

private theorem power_pass {src : List Nat} {toks : List Spec.Tok} {p f : Nat}
    {F : Nat → Option (Spec.Res Spec.Value)} {v : Spec.Node} {hit : Hit tree.NodeId} {nodes : View}
    (hfail : Eventually F .fail)
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p .await_primary)
      (resOf (.matched (.node v) hit.«end».val))) (hmv : Means nodes hit.value v) :
    Agree (fun n => (F n).bind (chooseNext 0
      ((cx src toks p n (passAlt .await_primary)).bind (chooseNext 1 (some .fail)))))
      f (ActQ src toks .power p nodes) nodes.Big (.Ok (some hit)) := by
  refine ⟨.alt 1 (.seq [.val (.node v)]), ?_, v, (power_actions _).2 _ _ _, hmv⟩
  obtain ⟨i, hi⟩ := hfail
  obtain ⟨j, hj⟩ := hev
  refine ⟨max i j, fun n hn => ?_⟩
  simp only [hi n (by scalar_tac), passX, hj n (by scalar_tac)]
  rfl

theorem power_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .power seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hA : RuleSpec toks src .await_primary expression.parse_await_primary x)
    (hF : RuleSpec toks src .factor expression.parse_factor x) :
    AltSpec toks src seeds pos powerBody x
      (fun n => (cx (specSrc src) (specToks toks) pos.val n (binAlt .await_primary .factor .DoubleStar)).bind
        (chooseNext 0 ((cx (specSrc src) (specToks toks) pos.val n (passAlt .await_primary)).bind
          (chooseNext 1 (some .fail))))) f (ActQ (specSrc src) (specToks toks) .power pos.val) := by
  simp only [binX_eq]
  intro s hg hml hm hms
  unfold powerBody expression.power_operator
  step with hA seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAg := agrees_fuel_le _ _ .await_primary _ _ hf _ g6
  have hAA := agree_of_agrees hAg (Q := fun _ _ => True) (fun _ _ _ => trivial)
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
      refine ⟨g1, g2, trivial, trivial, trivial, agree_first ?_ (by simp [resErr])⟩
      cases e with
      | InvalidSyntax _ =>
        exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val .await_primary).bind _) = none
        rw [show Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val .await_primary = none from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      obtain ⟨i, hi⟩ := hAA
      refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, i, fun n hn => ?_⟩
      simp only [passX, hi n hn]
      rfl
    | some left =>
      simp only []
      obtain ⟨lv, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      step with at_extra_spec s1 left.«end» .DoubleStar (Or.inl rfl) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 left.«end».val .DoubleStar g1.1 hlt hk
        have hnext := next_lt_at he g1.1 hlt hk (ExtraKind.ne_eof (Or.inl rfl))
        step as ⟨i1, hi1⟩
        step with hF seeds s1 i1 he (SeedsFit.later hfit (by have := g3.1; scalar_tac)) g1
          (by rw [hi1]; exact hnext) (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h2
        rw [hi1] at k6
        have hFF := agrees_fuel_le _ _ .factor _ _ hf _ k6
        have hRest := agree_tail (k := fun tr => .seq [.val (.node lv), .tok left.«end».val, tr])
          (Q' := fun _ _ => True)
          (agree_of_agrees hFF (Q := fun _ _ => True) (fun _ _ _ => trivial)) (fun _ _ _ => trivial)
        have hK : (fun n => seqK (specSrc src) (specToks toks) .DoubleStar .factor n
            (resOf (.matched (.node lv) left.«end».val))) =
            fun n => (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] (left.«end».val + 1)
              .factor).bind (tailRes (fun tr => .seq [.val (.node lv), .tok left.«end».val, tr])) :=
          funext (fun n => by simp [resOf, seqK, hk'])
        have hRest' : Agree (fun n => seqK (specSrc src) (specToks toks) .DoubleStar .factor n
            (resOf (.matched (.node lv) left.«end».val))) f (fun _ _ => True) (viewOf s2).Big r2 := by
          rw [hK]; exact hRest
        have hAll := agree_bind (mono_run _ _ pos.val .await_primary) hev hRest'
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            subst_vars
            refine ⟨k1, g2.trans k2, trivial, trivial, trivial, agree_first ?_ (by simp [resErr])⟩
            cases err <;> exact hAll
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only [WP.spec_ok]
            exact ⟨k1, g2.trans k2, g3.mono k2, g4, ⟨k5, k7⟩, power_pass hAll hev (hmv.grow k2.2)⟩
          | some right =>
            simp only []
            have hlt2 : pos.val < right.«end».val := by have := g3.1; have := k3.1; scalar_tac
            step with finish_range toks s2 (.Expr (.BinOp left.value .Pow right.value)) pos right.«end»
              k1 hr hlt2 k3.2.1 as ⟨r3, s3, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨rv, hsr, hmr⟩ := k6
              obtain ⟨hs0, hs1, hs2⟩ := k4
              refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, k3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow k5 f2.2, by rw [f3]; exact k7⟩,
                .alt 0 (.seq [.val (.node lv), .tok left.«end».val, .val (.node rv)]), ?_,
                ⟨.binOp lv .Pow rv (Spec.extra (specToks toks) pos.val right.«end».val),
                  (power_actions _).1 _ _ _ _ _, ?_⟩⟩
              · have e1 : Eventually (fun n => seqK (specSrc src) (specToks toks) .DoubleStar .factor n
                    (resOf (.matched (.node lv) left.«end».val)))
                    (.ok (.seq [.val (.node lv), .tok left.«end».val, .val (.node rv)]) right.«end».val) := by
                  rw [hK]
                  exact eventually_bind (ev_run hsr) (eventually_const (fun _ => rfl))
                exact eventually_bind (eventually_bind hev e1) (eventually_const (fun _ => rfl))
              · rw [extra_range toks pos.val right.«end».val hpl hel hs0 hs2, hn]
                exact binop_means (viewOf s2) _ _ _ _ _ _ _ hid (hmv.grow k2.2) hmr
      · rename_i hb
        simp only [WP.spec_ok]
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, power_pass ?_ hev hmv⟩
        exact eventually_bind hev (eventually_const (fun n => by
          simp [resOf, seqK, kindAt_of_not_at toks s1 left.«end».val .DoubleStar g1.1
            (fun h => hb (hbb.mpr h))]))

theorem power_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec toks src .await_primary expression.parse_await_primary x)
    (hF : RuleSpec toks src .factor expression.parse_factor x) :
    RawSpec toks src .power powerBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .power _ x pos s _ (fun n => ?_) hg hml hm hms
    (power_alt toks src seeds pos x _ (by scalar_tac) hfit he hr hp hA hF)
  rw [chain_run _ _ .power pos.val [binAlt .await_primary .factor .DoubleStar] (passAlt .await_primary)
    (power_not_leftRec) (power_body) n]
  rfl

theorem parse_power_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec toks src .await_primary expression.parse_await_primary c)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec toks src .factor expression.parse_factor c) :
    RuleSpec toks src .power expression.parse_power b := by
  rw [parse_power_eq]
  exact desc_rule_step toks src .power powerBody b
    (fun c hc => power_raw_step toks src hr c (hA c hc) (hF c hc))

end seedbed_python.parser
