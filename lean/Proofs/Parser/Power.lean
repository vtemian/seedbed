import Proofs.Parser.Inversion
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def seqK (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (op : token.TokenKind) (N : Spec.Rule)
    (n : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q =>
    if Spec.kindAt toks q = some op then
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) N).bind (tailRes (fun tr => .seq [t, .tok q, tr]))
    else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem binX_eq (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (R N : Spec.Rule)
    (op : token.TokenKind) :
    cx st src toks p n (binAlt R N op) =
      (Spec.run (Spec.grammar st) src toks n [] p R).bind (seqK st src toks op N n) := by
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

def powerOp : RuleFn := expression.power_operator

def powerBody : RuleFn := orElse powerOp expression.parse_await_primary

theorem parse_power_eq : expression.parse_power = viaDescend powerBody := by
  funext src s pos x
  unfold expression.parse_power viaDescend powerBody orElse powerOp
  rfl

theorem power_body (st : Spec.Stubs) : (Spec.grammar st).body .power =
    .choice ([binAlt .await_primary .factor .DoubleStar] ++ [passAlt .await_primary]) := rfl

theorem power_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .power = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem power_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q k l r, (Spec.grammar st).action src toks .power p q (.alt 0 (.seq [.val (.node l), .tok k, .val (.node r)])) =
      .node (.binOp l .Pow r (Spec.extra toks p q))) ∧
    (∀ p q v, (Spec.grammar st).action src toks .power p q (.alt 1 (.seq [.val (.node v)])) = .node v) :=
  ⟨fun p q k l r => action_bin st toks .power [.Pow] rfl (fun _ _ _ _ _ => rfl) p q k 0 .Pow l r rfl,
    fun p q v => action_pass st toks .power [.Pow] rfl (fun _ _ _ _ _ => rfl) p q 1 v rfl⟩

theorem power_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .power seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hA : RuleSpec st toks src .await_primary expression.parse_await_primary x)
    (hF : RuleSpec st toks src .factor expression.parse_factor x) :
    AltSpec st toks src seeds pos powerOp x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (binAlt .await_primary .factor .DoubleStar)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .power pos.val nodes (.alt 0 t) hit) := by
  have hFe : (fun n => cx st (specSrc src) (specToks toks) pos.val n (binAlt .await_primary .factor .DoubleStar)) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .await_primary).bind
        (seqK st (specSrc src) (specToks toks) .DoubleStar .factor n) :=
    funext (fun n => binX_eq st _ _ pos.val n _ _ _)
  rw [hFe]
  intro s hg hml hm hms
  unfold powerOp expression.power_operator
  step with hA seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAg := agrees_fuel_le st _ _ .await_primary _ _ hf _ g6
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax _ =>
        exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .await_primary).bind _) = none
        rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .await_primary = none from hAA]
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
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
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
        have hFF := agrees_fuel_le st _ _ .factor _ _ hf _ k6
        have hRest := agree_tail (k := fun tr => .seq [.val (.node lv), .tok left.«end».val, tr])
          (Q' := fun _ _ => True)
          (agree_of_agrees hFF (Q := fun _ _ => True) (fun _ _ _ => trivial)) (fun _ _ _ => trivial)
        have hK : (fun n => seqK st (specSrc src) (specToks toks) .DoubleStar .factor n
            (resOf (.matched (.node lv) left.«end».val))) =
            fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (left.«end».val + 1)
              .factor).bind (tailRes (fun tr => .seq [.val (.node lv), .tok left.«end».val, tr])) :=
          funext (fun n => by simp [resOf, seqK, hk'])
        have hRest' : Agree (fun n => seqK st (specSrc src) (specToks toks) .DoubleStar .factor n
            (resOf (.matched (.node lv) left.«end».val))) f (fun _ _ => True) (viewOf s2).Big r2 := by
          rw [hK]; exact hRest
        have hAll := agree_bind (mono_run st _ _ pos.val .await_primary) hev hRest'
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
            refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
            cases err <;> exact hAll
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨k1, g2.trans k2, trivial, trivial, ⟨k5, k7⟩, hAll⟩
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
                .seq [.val (.node lv), .tok left.«end».val, .val (.node rv)], ?_,
                ⟨.binOp lv .Pow rv (Spec.extra (specToks toks) pos.val right.«end».val),
                  (power_actions st _).1 _ _ _ _ _, ?_⟩⟩
              · have e1 : Eventually (fun n => seqK st (specSrc src) (specToks toks) .DoubleStar .factor n
                    (resOf (.matched (.node lv) left.«end».val)))
                    (.ok (.seq [.val (.node lv), .tok left.«end».val, .val (.node rv)]) right.«end».val) := by
                  rw [hK]
                  exact eventually_bind (ev_run hsr) (eventually_const (fun _ => rfl))
                exact eventually_bind hev e1
              · rw [extra_range toks pos.val right.«end».val hpl hel hs0 hs2, hn]
                exact binop_means (viewOf s2) _ _ _ _ _ _ _ hid (hmv.grow k2.2) hmr
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, seqK, kindAt_of_not_at toks s1 left.«end».val .DoubleStar g1.1
            (fun h => hb (hbb.mpr h))]))⟩

theorem power_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec st toks src .await_primary expression.parse_await_primary x)
    (hF : RuleSpec st toks src .factor expression.parse_factor x) :
    RawSpec st toks src .power powerBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold powerBody
  refine raw_of_alt st toks src seeds .power _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x powerOp _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (binAlt .await_primary .factor .DoubleStar))
      (power_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hA hF)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .power .await_primary 1 _ pos x _ (fun q v => (power_actions st _).2 _ q v)
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hA)))
  rw [chain_run st _ _ .power pos.val [binAlt .await_primary .factor .DoubleStar] (passAlt .await_primary)
    (power_not_leftRec st) (power_body st) n]
  rfl

theorem parse_power_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .await_primary expression.parse_await_primary c)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .factor expression.parse_factor c) :
    RuleSpec st toks src .power expression.parse_power b := by
  rw [parse_power_eq]
  exact desc_rule_step st toks src .power powerBody b
    (fun c hc => power_raw_step st toks src hr c (hA c hc) (hF c hc))

end seedbed_python.parser
