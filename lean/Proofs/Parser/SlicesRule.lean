import Proofs.Parser.SlicesAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev slicesAlt1 : Spec.Peg Spec.Rule := .seq [.gather (.tok .Comma) elemS, .opt (.tok .Comma)]

theorem kind_comma (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.Comma.read_discriminant ↔ k = .Comma := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem meansAllS_cons {vw : View} {first : tree.NodeId} {a : Spec.Node} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (hf : Means vw first a) (h : CollectsS vw ids acc) :
    MeansAll vw (first :: ids) (a :: Spec.altNodes acc) := by
  obtain ⟨K1, h1⟩ := MeansAll.single hf
  obtain ⟨K2, h2⟩ := h.mapM
  refine ⟨max K1 K2, fun K' hK' => ?_⟩
  have a1 := h1 K' (Nat.le_trans (Nat.le_max_left _ _) hK')
  have a2 := h2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')
  simp only [List.mapM_cons, List.mapM_nil] at a1 ⊢
  simp only [a2]
  cases hm : meaning vw K' first with
  | none => simp [hm] at a1
  | some x =>
    simp only [hm] at a1
    simp at a1
    simp [a1]

theorem gatherS_err (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {e : error.ParseError}
    (h : Agree (fun n => cx (specSrc src) (specToks toks) p n elemS) f Q2 L (.Err e)) :
    Agree (fun n => SQ (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) =
      fun n => (cx (specSrc src) (specToks toks) p n elemS).bind
        (gatherKS src toks n rest acc) := funext (fun n => sq_gatherS src toks n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [Agree] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gatherS_none (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (h : Agree (fun n => cx (specSrc src) (specToks toks) p n elemS) f Q2 L (.Ok none)) :
    Agree (fun n => SQ (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) =
      fun n => (cx (specSrc src) (specToks toks) p n elemS).bind
        (gatherKS src toks n rest acc) := funext (fun n => sq_gatherS src toks n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))

theorem slicesActionOne (toks : List Spec.Tok) (p q : Nat)
    (items : List (Spec.PTree Spec.Value)) (o : Option (Spec.PTree Spec.Value)) :
    Spec.pythonGrammar.action src toks .slices p q (.alt 1 (.seq [.list items, .opt o])) =
      .node (.tuple (Spec.altNodes items) .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.spineAction, Spec.slicesAction]

def slicesTuple (item : RuleFn) : RuleFn := fun src s pos y => do
  let (r, s1) ← item src s pos y
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some first => expression.slices_tuple src s1 pos y first
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem slices_tuple_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfS : SeedsFit .slice seeds pos.val) (hfT : SeedsFit .starred_expression seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec toks src .slice display.parse_slice y)
    (hT : RuleSpec toks src .starred_expression argument.parse_starred_expression y) :
    AltSpec toks src seeds pos (slicesTuple expression.slice_or_starred) y
      (fun n => cx (specSrc src) (specToks toks) pos.val n slicesAlt1) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .slices pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold slicesTuple expression.slices_tuple
  step with item_alt toks src seeds pos y f hf he hp hfS hfT hS hT s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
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
      exact ⟨g1, g2, trivial, trivial, trivial, gatherS_err src toks _ _ _ f g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, g5, gatherS_none src toks _ _ _ f g6⟩
    | some first =>
      simp only []
      obtain ⟨t0, hev, j, av, ht0, hmv⟩ := g6
      subst ht0
      obtain ⟨g31, g32, g33⟩ := g3
      have hadv := elem_adv toks src pos.val first.«end».val _ hp.le hev
      obtain ⟨g41, g42, g43⟩ := g4
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with slices_gather_step toks src seeds hr y f hf first.«end» he
        (SeedsFit.later hfS hadv) (SeedsFit.later hfT hadv) hS hT s1 first _ items0 hq0i (Nat.le_refl _)
        g32 ⟨g41, g42, g43⟩ g1 (by rw [g2.1]; exact hml) g5.1 g5.2 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact gatherRS_error src toks pos.val first.«end».val _ [.opt (.tok .Comma)] [] hev b3
          | TooDeep o =>
            exact gatherRS_none src toks pos.val first.«end».val f _ [.opt (.tok .Comma)] [] hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have ht2 := b1.1
        step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he ht2 val1.«end» e2 c3 c1.1 he2
        have hmall : MeansAll (viewOf s2) val1.items.val (av :: Spec.altNodes acc') := by
          rw [c6]
          exact meansAllS_cons (hmv.grow b2.2) c7
        have hpe : pos.val < e2.val := by scalar_tac
        refine WP.spec_mono (tuple_fin_spec toks hr s2 val1.items pos e2 b1 hpe o2 _ hmall) ?_
        rintro ⟨r4, s4⟩ ⟨f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmeans⟩
        · exact ⟨f1, g2.trans (b2.trans f2), trivial, trivial, trivial, hbig⟩
        · obtain ⟨hs0, hs1, hs2⟩ := o1
          have hrest : Eventually (fun n => SQ (specSrc src) (specToks toks) n
              [.opt (.tok .Comma)] ([] ++ [.list (Spec.PTree.alt j (.val (.node av)) :: acc')])
              val1.«end».val)
              (.ok (.seq [.list (Spec.PTree.alt j (.val (.node av)) :: acc'), .opt
                (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
                  then some (.tok val1.«end».val) else none)]) e2.val) := by
            rcases o4 with ⟨hk, hee⟩ | ⟨hk, hee⟩
            · exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hee])
            · have hv : e2.val = val1.«end».val := by rw [hee]
              exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hv])
          refine ⟨f1, g2.trans (b2.trans f2), ⟨by scalar_tac, o2, hid⟩, ⟨hs0, hs1, hs2⟩,
            ⟨by rw [f3]; exact MemoCorrect.grow c4 f2.2, by rw [f3]; exact c5⟩,
            .seq [.list (Spec.PTree.alt j (.val (.node av)) :: acc'), .opt
              (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
                then some (.tok val1.«end».val) else none)],
            gatherRS_ok src toks pos.val first.«end».val _ _ _ _ _ hev c8 hrest, ?_⟩
          refine ⟨.tuple (Spec.altNodes (Spec.PTree.alt j (.val (.node av)) :: acc')) .Load
            (Spec.extra (specToks toks) pos.val e2.val), slicesActionOne _ _ _ _ _, ?_⟩
          rw [extra_range toks pos.val e2.val hp hs1 hs0 hs2]
          exact hmeans

def restoreOnMiss (g : RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← g src s pos x
  match r with
  | .Ok none => ok (.Ok none, s)
  | _ => ok (r, s1)

theorem restoreOnMiss_alt {toks : alloc.vec.Vec token.Token} {src : Slice U8} {seeds : Seeds}
    {pos x : Usize} {g : RuleFn} {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (h : AltSpec toks src seeds pos g x F f Q) :
    AltSpec toks src seeds pos (restoreOnMiss g) x F f Q := by
  intro s hg hml hm hms
  unfold restoreOnMiss
  step with h s hg hml hm hms as ⟨r, s1, h1⟩
  rcases r with (_ | first) | e <;> simp only [WP.spec_ok]
  · obtain ⟨_, _, _, _, _, h6⟩ := h1
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, h6⟩
  · exact h1
  · exact h1

def slicesBody : RuleFn := fun src s pos y => do
  let (r, s1) ← display.parse_slice src s pos y
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => slicesTuple argument.parse_starred_expression src s1 pos y
    | some first =>
      let comma ← parser.«at» s1 first.«end» .Comma
      if comma then expression.slices_tuple src s1 pos y first
      else ok (.Ok val, s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem parse_slices_eq : expression.parse_slices = viaDescend slicesBody := by
  funext src s pos x
  unfold expression.parse_slices viaDescend slicesBody slicesTuple
  rfl

theorem slices_body_eq (src : Slice U8) (s : Parser) (pos x : Usize)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s1 : Parser)
    (h : display.parse_slice src s pos x = ok (r, s1)) :
    slicesBody src s pos x = orElse (restoreOnMiss (notFollowedFn .Comma display.parse_slice))
      (slicesTuple expression.slice_or_starred) src s pos x := by
  unfold slicesBody orElse restoreOnMiss notFollowedFn slicesTuple expression.slice_or_starred
  rcases r with (_ | first) | e
  · simp [h, core.result.Result.Insts.CoreOpsTry.branch, no_match]
  · obtain ⟨comma, hc, _⟩ := result_witness (at_kind_spec s1 first.«end» .Comma kind_comma)
    cases comma <;> simp [h, hc, core.result.Result.Insts.CoreOpsTry.branch, no_match]
  · simp [h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem slices_body : Spec.pythonGrammar.body .slices =
    .choice ([.seq [.ref .slice, .notAhead (.tok .Comma)]] ++ [slicesAlt1]) := rfl

theorem slices_not_leftRec : Spec.pythonGrammar.leftRec .slices = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem slices_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hS : RuleSpec toks src .slice display.parse_slice x)
    (hT : RuleSpec toks src .starred_expression argument.parse_starred_expression x) :
    RawSpec toks src .slices slicesBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  obtain ⟨⟨r, s1⟩, h, _⟩ := result_witness
    (hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms)
  rw [slices_body_eq src s pos x r s1 h]
  refine raw_of_alt toks src seeds .slices _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (.seq [.ref .slice, .notAhead (.tok .Comma)]))
      (restoreOnMiss_alt (not_followed_alt toks src seeds .slices .slice 0 _ .Comma kind_comma pos x
        (fun q v => by
          simp [grammar_action, Spec.spineAction, Spec.slicesAction])
        _ (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS))
      (last_spec toks src seeds pos x _ _ _ 1 _
        (slices_tuple_alt toks src seeds pos x _ (by scalar_tac)
          (SeedsFit.lower hfit (by decide)) (SeedsFit.lower hfit (by decide)) he hr hp hS hT)))
  rw [chain_run _ _ .slices pos.val [.seq [.ref .slice, .notAhead (.tok .Comma)]] slicesAlt1
    (slices_not_leftRec) (slices_body) n]
  rfl

theorem parse_slices_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .slice display.parse_slice c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .starred_expression argument.parse_starred_expression c) :
    RuleSpec toks src .slices expression.parse_slices b := by
  rw [parse_slices_eq]
  exact desc_rule_step toks src .slices slicesBody b
    (fun c hc => slices_raw_step toks src hr c (hS c hc) (hT c hc))

end seedbed_python.parser
