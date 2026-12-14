import Proofs.Parser.WithItemTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def withItemBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← expression.parse_expression source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some context => do
      let (r2, state2) ← compound.with_item_target source state1 context.«end» val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        match val2 with
        | none =>
          action.finish state2 (tree.NodeKind.WithItem
            { context_expr := context.value, optional_vars := none }) pos context.«end»
        | some target =>
          action.finish state2 (tree.NodeKind.WithItem
            { context_expr := context.value, optional_vars := some target.value }) pos target.«end»
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state2)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_with_item_eq : compound.parse_with_item = viaDescend withItemBody := by
  funext src s pos x
  unfold compound.parse_with_item viaDescend withItemBody
  rfl

theorem wiK_ok (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n e : Nat)
    (te : Spec.PTree Spec.Value) :
    wiK st src toks n (.ok te e) =
      (SQ st src toks n withItemR1 [te] e).bind
        (chooseNext 0 (some (.ok (.alt 1 (.seq [te])) e))) := by
  simp [wiK, kont, SQ_nil, chooseNext]

theorem with_item_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .with_item seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hS : RuleSpec st toks src .star_target target.parse_star_target x) :
    AltSpec st toks src seeds pos withItemBody x
      (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withItemAlt0] 0
        (cx st (specSrc src) (specToks toks) pos.val n withItemAlt1)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .with_item pos.val nodes t hit) := by
  intro s hg hml hm hms
  have hF := wi_chain st (specSrc src) (specToks toks) pos.val
  have hF' : (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withItemAlt0] 0
        (cx st (specSrc src) (specToks toks) pos.val n withItemAlt1)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .expression).bind
        (wiK st (specSrc src) (specToks toks) n) := funext hF
  unfold withItemBody
  step with hE seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, hh⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hh
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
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
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      rw [hF']
      cases e with
      | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .expression).bind _) = none
        rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .expression = none
          from hAA]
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
      refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ?_⟩
      rw [hF']
      exact eventually_bind hAA (eventually_const (fun _ => rfl))
    | some ctx =>
      simp only []
      obtain ⟨cv, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨hs0, hs1, hs2⟩ := g4
      have hpl : pos.val ≤ (specToks toks).length := by simp [specToks]; scalar_tac
      have hlt : pos.val < ctx.«end».val :=
        specAns_adv st _ _ .expression pos.val ctx.«end».val _ rfl hpl hsa
      have hfitT : SeedsFit .star_target seeds (ctx.«end».val + 1) :=
        SeedsFit.later hfit (by scalar_tac)
      step with with_item_target_agree st toks src seeds he x f hf ctx.«end» hfitT hS
        (.val (.node cv)) s1 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, k1, k2, k3, k4, k5, k6, k7⟩
      have hFa : ∀ n, (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withItemAlt0] 0
          (cx st (specSrc src) (specToks toks) pos.val n withItemAlt1)) n =
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .expression).bind
            (wiK st (specSrc src) (specToks toks) n) := fun n => hF n
      have hev' : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []
          pos.val .expression) (.ok (.val (.node cv)) ctx.«end».val) := hev
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
          rw [hF']
          refine agree_bind (mono_run st _ _ _ _) hev' ?_
          simp only [wiK_ok]
          cases e with
          | InvalidSyntax o =>
            refine agree_first ?_ (by simp)
            exact k7
          | TooDeep o =>
            refine agree_first ?_ (by simp)
            exact k7
          | TooLarge => exact k7
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | none =>
          simp only []
          step with finish_range toks s2 (.WithItem ⟨ctx.value, none⟩) pos ctx.«end» k1 hr hlt g32
            as ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn⟩
          · refine ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, ?_⟩
            rw [hF']
            refine agree_bind (mono_run st _ _ _ _) hev' ?_
            exact hlen
          · refine ⟨f1, g2.trans (k2.trans f2),
              ⟨hlt.le, g32, by rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow k6.1 f2.2, by rw [f3]; exact k6.2⟩, ?_⟩
            rw [hF']
            refine agree_bind (mono_run st _ _ _ _) hev' ?_
            simp only [wiK_ok]
            refine ⟨.alt 1 (.seq [.val (.node cv)]), eventually_bind k7 (eventually_const (fun n => rfl)),
              .withItem cv none (Spec.extra (specToks toks) pos.val ctx.«end».val),
              (with_item_actions st _ _ _ _ 0 cv cv).2, ?_⟩
            rw [extra_range toks pos.val ctx.«end».val hpl' hel hs0 hs2, hn]
            obtain ⟨k, hk⟩ := hmv.grow k2.2
            exact with_item_means (viewOf s2) id ctx.value none cv none _ k hid hk rfl
        | some target =>
          simp only []
          obtain ⟨t', hev2, tv, htv, hmt⟩ := k7
          subst htv
          have hlt2 : ctx.«end».val < target.«end».val := k5 target rfl
          obtain ⟨k31, k32, k33⟩ := k3
          obtain ⟨ht0, ht1, ht2⟩ := k4
          step with finish_range toks s2 (.WithItem ⟨ctx.value, some target.value⟩) pos target.«end» k1 hr
            (by scalar_tac) k32 as ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn⟩
          · refine ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, ?_⟩
            rw [hF']
            refine agree_bind (mono_run st _ _ _ _) hev' ?_
            exact hlen
          · refine ⟨f1, g2.trans (k2.trans f2),
              ⟨by scalar_tac, k32, by rw [viewOf_nodes hn]; simp [hid]⟩, ⟨ht0, ht1, ht2⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow k6.1 f2.2, by rw [f3]; exact k6.2⟩, ?_⟩
            rw [hF']
            refine agree_bind (mono_run st _ _ _ _) hev' ?_
            simp only [wiK_ok]
            refine ⟨.alt 0 (.seq [.val (.node cv), .tok ctx.«end».val, .val (.node tv), .empty]),
              eventually_bind hev2 (eventually_const (fun n => rfl)),
              .withItem cv (some tv) (Spec.extra (specToks toks) pos.val target.«end».val),
              (with_item_actions st _ _ _ _ ctx.«end».val cv tv).1, ?_⟩
            rw [extra_range toks pos.val target.«end».val hpl' hel ht0 ht2, hn]
            obtain ⟨ka, hka⟩ := hmv.grow k2.2
            obtain ⟨kb, hkb⟩ := hmt
            have e1 := meaning_le_gen (View.Sub.refl (viewOf s2)) ka (max ka kb) (by scalar_tac) _ _ hka
            have e2 := meaning_le_gen (View.Sub.refl (viewOf s2)) kb (max ka kb) (by scalar_tac) _ _ hkb
            exact with_item_means (viewOf s2) id ctx.value (some target.value) cv (some tv) _ (max ka kb)
              hid e1 (by simp [e2])

theorem with_item_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hS : RuleSpec st toks src .star_target target.parse_star_target x) :
    RawSpec st toks src .with_item withItemBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .with_item _ x pos s _ (fun n => ?_) hg hml hm hms
    (with_item_alt st toks src seeds hr pos x _ (by scalar_tac) hfit he hp hE hS)
  rw [chain_run st _ _ .with_item pos.val [withItemAlt0] withItemAlt1 (with_item_not_leftRec st)
    (with_item_body st) n]
  rfl

theorem parse_with_item_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_target target.parse_star_target c) :
    RuleSpec st toks src .with_item compound.parse_with_item b := by
  rw [parse_with_item_eq]
  exact desc_rule_step st toks src .with_item withItemBody b
    (fun c hc => with_item_raw_step st toks src hr c (hE c hc) (hS c hc))

end seedbed_python.parser
