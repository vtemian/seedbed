import Proofs.Parser.KvLoop
import Proofs.Parser.StarSingle
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev KvsT := alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId

theorem singleton_optional_content (key : Option tree.NodeId) :
    display.singleton_optional key ⦃ v => v.val = [key] ⦄ := by
  unfold display.singleton_optional
  step*

def GPostD (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (first : Hit KvT) (t0 : Spec.PTree Spec.Value)
    (s' : Parser) : core.result.Result display.PairSequence error.ParseError → Prop
  | .Ok q' => PairSeqOk toks q' ∧ first.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ks ids acc', q'.keys.val = first.value.1 :: ks ∧ q'.values.val = first.value.2 :: ids ∧
        (ids ≠ [] → first.«end».val < q'.«end».val) ∧ CollectsD (viewOf s') ks ids acc' ∧
        IterAns (GD st src toks) toks.val.length [t0] first.«end».val
          (.ok (.list (t0 :: acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GD st src toks) toks.val.length [t0] first.«end».val .error
  | .Err (.TooDeep _) => IterNone (GD st src toks) f [t0] first.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem dskvs_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos0 : Usize)
    (he : EndsEof toks) (hfD : SeedsFit .double_starred_kvpair seeds pos0.val)
    (hK : SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair y)
    (s : Parser) (first : Hit KvT) (t0 : Spec.PTree Spec.Value)
    (keys0 : alloc.vec.Vec (Option tree.NodeId)) (values0 : alloc.vec.Vec tree.NodeId)
    (hk0 : keys0.val = [first.value.1]) (hv0 : values0.val = [first.value.2])
    (hpe : pos0.val ≤ first.«end».val) (hq : first.«end».val ≤ toks.val.length)
    (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    display.repeat_pairs src s y ⟨keys0, values0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPostD st toks src seeds f first t0 s' r ⦄ := by
  unfold display.repeat_pairs
  refine WP.spec_mono (repeat_loop_stepD st toks src seeds hr y f pos0
    (fun e he' => gd_alt st toks src seeds e y f hf he (SeedsFit.later hfD (by scalar_tac)) hK)
    (toks.val.length - first.«end».val + 1)
    s ⟨keys0, values0, first.«end»⟩ [t0] (by simp only []; scalar_tac) hpe
    (by unfold PairSeqOk; simp only [hk0, hv0]; exact ⟨hq, by simp, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ks, ids, acc', c6, c6', c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c6' c8 c9
    refine ⟨c1, c2, c3, c4, c5, ks, ids, acc', ?_, ?_, c9, c7, ?_⟩
    · rw [c6, hk0]; rfl
    · rw [c6', hv0]; rfl
    · simpa using c8
  | .Err (.InvalidSyntax _), c => exact c
  | .Err (.TooDeep _), c => exact c
  | .Err .TooLarge, c => exact c

theorem gatherD_err {T1 T2 : Type} (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit T1 → Prop} {Q2 : Spec.PTree Spec.Value → Hit T2 → Prop} {L : Prop}
    {e : error.ParseError}
    (h : AgreeG (fun n => cx st (specSrc src) (specToks toks) p n elemD) f Q2 L (.Err e)) :
    AgreeG (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemD).bind
        (gatherKD st src toks n rest acc) := funext (fun n => sq_gatherD st src toks n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [AgreeG] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gatherD_none {T1 T2 : Type} (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit T1 → Prop} {Q2 : Spec.PTree Spec.Value → Hit T2 → Prop} {L : Prop}
    (h : AgreeG (fun n => cx st (specSrc src) (specToks toks) p n elemD) f Q2 L (.Ok none)) :
    AgreeG (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemD).bind
        (gatherKD st src toks n rest acc) := funext (fun n => sq_gatherD st src toks n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))

def dskvsAlt : Spec.Peg Spec.Rule := .seq [.gather (.tok .Comma) elemD, .opt (.tok .Comma)]

def dskvsBody : PairFnT KvsT := fun source state pos val => do
  let (r1, state1) ← display.parse_double_starred_kvpair source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match KvsT
      ok (r2, state1)
    | some first =>
      let (o, ni) := first.value
      let v ← display.singleton_optional o
      let v1 ← action.singleton_seq ni
      let (r2, state2) ← display.repeat_pairs source state1 val ⟨v, v1, first.«end»⟩
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let «end» ← parser.optional state2 val2.«end» token.TokenKind.Comma
        let r3 ← matched (val2.keys, val2.values) «end»
        ok (r3, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit KvsT)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit KvsT)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_dskvs_eq : display.parse_double_starred_kvpairs = viaDescendG dskvsBody := by
  funext src s pos x
  unfold display.parse_double_starred_kvpairs viaDescendG dskvsBody
  rfl

theorem dskvs_body (st : Spec.Stubs) : (Spec.grammar st).body .double_starred_kvpairs =
    .choice ([] ++ [dskvsAlt]) := rfl

theorem dskvs_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .double_starred_kvpairs = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem dskvsActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat)
    (items : List (Spec.PTree Spec.Value)) (o : Option (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .double_starred_kvpairs p q (.alt 0 (.seq [.list items, .opt o])) =
      .pairs (Spec.pairKeys items) (Spec.pairValues items) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.doubleStarredKvpairsAction]

theorem dskvs_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfD : SeedsFit .double_starred_kvpair seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hK : SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair y) :
    AltSpecG st toks src seeds pos dskvsBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n dskvsAlt) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .double_starred_kvpairs pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold dskvsBody
  step with hK seeds s pos he hfD hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have g6a : AgreeG (fun n => cx st (specSrc src) (specToks toks) pos.val n elemD) f
      (fun (_ : Spec.PTree Spec.Value) (_ : Hit KvT) => True) (viewOf s1).Big r1 := by
    simp only [elemD, cx_ref]
    exact agreeG_of_agreesG (agreesG_fuel_le st _ _ _ _ _ hf _ g6) (fun _ _ _ => trivial)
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
      exact ⟨g1, g2, trivial, trivial, trivial, gatherD_err st src toks _ _ _ f g6a⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, gatherD_none st src toks _ _ _ f g6a⟩
    | some first =>
      rcases first with ⟨⟨o, ni⟩, fend⟩
      simp only []
      obtain ⟨v0, hsa0, ko0, n0, rfl, hmk0, hmn0⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨g41, g42, g43⟩ := g4
      have hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n elemD)
          (.ok (.val (.pair ko0 n0)) fend.val) := by
        simp only [elemD, cx_ref]
        exact ev_run hsa0
      have hadv := elemD_adv st toks src pos.val fend.val _ hp.le hev
      step with singleton_optional_content as ⟨keys0, hk0⟩
      step with singleton_seq_content as ⟨values0, hv0⟩
      step with dskvs_gather_step st toks src seeds hr y f hf fend he (SeedsFit.later hfD hadv) hK s1 ⟨(o, ni), fend⟩
        (.val (.pair ko0 n0)) keys0 values0 hk0 hv0 (Nat.le_refl _) g32 ⟨g41, g42, g43⟩ g1
        (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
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
          | InvalidSyntax o' =>
            exact gatherRD_error st src toks pos.val fend.val _ [.opt (.tok .Comma)] [] hev b3
          | TooDeep o' =>
            exact gatherRD_none st src toks pos.val fend.val f _ [.opt (.tok .Comma)] [] hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ks, ids, acc', c6, c6', c9, c7, c8⟩ := b3
        simp only [] at c6 c6' c8
        simp only []
        have ht2 := b1.1
        step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he ht2 val1.«end» e2 c3 c1.1 he2
        have hC : CollectsD (viewOf s2) (o :: ks) (ni :: ids) (.val (.pair ko0 n0) :: acc') :=
          .cons (hmk0.grow b2.2) (hmn0.grow b2.2) c7
        obtain ⟨K1, hK1⟩ := hC.keys
        obtain ⟨K2, hK2⟩ := hC.values
        have hmo : MeansOAll (viewOf s2) val1.keys.val (Spec.pairKeys (.val (.pair ko0 n0) :: acc')) :=
          ⟨K1, fun K' hK' => by rw [c6]; exact hK1 K' hK'⟩
        have hmv : MeansAll (viewOf s2) val1.values.val (Spec.pairValues (.val (.pair ko0 n0) :: acc')) :=
          ⟨K2, fun K' hK' => by rw [c6']; exact hK2 K' hK'⟩
        step as ⟨r4, hr4⟩
        subst hr4
        obtain ⟨hs0, hs1, hs2⟩ := o1
        have hrest : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
            [.opt (.tok .Comma)] ([] ++ [.list (Spec.PTree.val (.pair ko0 n0) :: acc')])
            val1.«end».val)
            (.ok (.seq [.list (Spec.PTree.val (.pair ko0 n0) :: acc'), .opt
              (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
                then some (.tok val1.«end».val) else none)]) e2.val) := by
          rcases o4 with ⟨hk, hee⟩ | ⟨hk, hee⟩
          · exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hee])
          · have hv : e2.val = val1.«end».val := by rw [hee]
            exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hv])
        refine ⟨b1, g2.trans b2, ⟨by scalar_tac, o2, hmo.lt, hmv.lt⟩, ⟨hs0, hs1, hs2⟩, ⟨c4, c5⟩,
          .seq [.list (Spec.PTree.val (.pair ko0 n0) :: acc'), .opt
            (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
              then some (.tok val1.«end».val) else none)],
          gatherRD_ok st src toks pos.val fend.val _ _ _ _ _ hev c8 hrest,
          .pairs (Spec.pairKeys (.val (.pair ko0 n0) :: acc')) (Spec.pairValues (.val (.pair ko0 n0) :: acc')),
          dskvsActionHolds st _ _ _ _ _, _, _, rfl, hmo, hmv⟩

theorem dskvs_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hK : SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair x) :
    RawSpecG st toks src .double_starred_kvpairs dskvsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .double_starred_kvpairs _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG st toks src seeds pos x _ _ _ 0 _
      (dskvs_alt st toks src seeds pos x _ (by scalar_tac) (SeedsFit.lower hfit (by simp [rank])) he hr hp hK))
  rw [chain_run st _ _ .double_starred_kvpairs pos.val [] dskvsAlt (dskvs_not_leftRec st) (dskvs_body st) n]
  rfl

theorem parse_double_starred_kvpairs_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hK : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair c) :
    SpecG st toks src .double_starred_kvpairs display.parse_double_starred_kvpairs b := by
  rw [parse_dskvs_eq]
  exact desc_g_step st toks src .double_starred_kvpairs dskvsBody b
    (fun c hc => dskvs_raw_step st toks src hr c (hK c hc))

end seedbed_python.parser
