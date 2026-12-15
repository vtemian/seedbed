import Proofs.Parser.PatPairGather
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

variable (R E : Spec.Rule) (which : pattern.PairItem)

def pairsAlt : Spec.Peg Spec.Rule := .seq [.gather (.tok .Comma) (elemP E)]

def pairsBody : PairFnT KvsT := fun source state pos val => do
  let (r1, state1) ← pattern.parse_pair_item source state pos val which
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
      let (r2, state2) ← pattern.repeat_pair_item source state1 val which ⟨v, v1, first.«end»⟩
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← matched (val2.keys, val2.values) val2.«end»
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

theorem pairs_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfD : SeedsFit E seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hE : Spec.Rule.advances E = true)
    (hact : ∀ (toks : List Spec.Tok) (p q : Nat) (items : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) toks R p q (.alt 0 (.seq [.list items])) =
        .pairs (Spec.pairKeys items) (Spec.pairValues items))
    (hK : SpecG st toks src E (fun src s pos b => pattern.parse_pair_item src s pos b which) y) :
    AltSpecG st toks src seeds pos (pairsBody which) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (pairsAlt E)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold pairsBody
  step with hK seeds s pos he hfD hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have g6a : AgreeG (fun n => cx st (specSrc src) (specToks toks) pos.val n (elemP E)) f
      (fun (_ : Spec.PTree Spec.Value) (_ : Hit KvT) => True) (viewOf s1).Big r1 := by
    simp only [elemP, cx_ref]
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
      exact ⟨g1, g2, trivial, trivial, trivial, gatherP_err E st src toks _ _ _ f g6a⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, gatherP_none E st src toks _ _ _ f g6a⟩
    | some first =>
      rcases first with ⟨⟨o, ni⟩, fend⟩
      simp only []
      obtain ⟨v0, hsa0, ko0, n0, rfl, hmk0, hmn0⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨g41, g42, g43⟩ := g4
      have hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n (elemP E))
          (.ok (.val (.pair ko0 n0)) fend.val) := by
        simp only [elemP, cx_ref]
        exact ev_run hsa0
      have hadv := elemP_adv E st toks src pos.val fend.val _ hE hp.le hev
      step with singleton_optional_content as ⟨keys0, hk0⟩
      step with singleton_seq_content as ⟨values0, hv0⟩
      step with pair_gather_step E which st toks src seeds hr y f hf fend he (SeedsFit.later hfD hadv) hK s1
        ⟨(o, ni), fend⟩ (.val (.pair ko0 n0)) keys0 values0 hk0 hv0 (Nat.le_refl _) g32 ⟨g41, g42, g43⟩ g1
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
            exact gatherRP_error E st src toks pos.val fend.val _ [] [] hev b3
          | TooDeep o' =>
            exact gatherRP_none E st src toks pos.val fend.val f _ [] [] hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ks, ids, acc', c6, c6', c9, c7, c8⟩ := b3
        simp only [] at c6 c6' c8
        simp only []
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
        have hrest : Eventually (fun n => SQ st (specSrc src) (specToks toks) n [] ([] ++ [.list (Spec.PTree.val (.pair ko0 n0) :: acc')])
            val1.«end».val) (.ok (.seq [.list (Spec.PTree.val (.pair ko0 n0) :: acc')]) val1.«end».val) :=
          eventually_const (fun n => by simp [SQ_nil])
        refine ⟨b1, g2.trans b2, ⟨by scalar_tac, c1.1, hmo.lt, hmv.lt⟩, c3,
          ⟨c4, c5⟩, .seq [.list (Spec.PTree.val (.pair ko0 n0) :: acc')],
          gatherRP_ok E st src toks pos.val fend.val _ _ _ [] [] hev c8 hrest,
          .pairs (Spec.pairKeys (.val (.pair ko0 n0) :: acc')) (Spec.pairValues (.val (.pair ko0 n0) :: acc')),
          hact _ _ _ _, _, _, rfl, hmo, hmv⟩

end seedbed_python.parser
