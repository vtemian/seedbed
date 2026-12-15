import Proofs.Parser.TypeParamFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tpAlt0 : Spec.Peg Spec.Rule :=
  .seq [.tok .Name, .opt (.ref .type_param_bound), .opt (.ref .type_param_default)]

def typeVarBody : RuleFn := fun src state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    optCall type_param.parse_type_param_bound (fun val state1 => do
      let (bound, after_bound) ←
        match val with
        | none => ok (none, i)
        | some hit => ok (some hit.value, hit.«end»)
      optCall type_param.parse_type_param_default (fun val1 state2 => do
        let (default_value, «end») ←
          match val1 with
          | none => ok (none, after_bound)
          | some hit => ok (some hit.value, hit.«end»)
        let tr ← parser.action.node_range state2 pos i
        parser.action.finish state2
          (tree.NodeKind.TypeParam (tree.TypeParam.TypeVar tr bound default_value)) pos «end»)
        src state1 after_bound budget) src state i budget
  else
    let r ← parser.no_match tree.NodeId
    ok (r, state)

theorem type_var_eq : type_param.type_var = typeVarBody := by
  funext src s pos x
  unfold type_param.type_var typeVarBody optCall
  rfl

theorem type_var_leaf (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos i e : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (bound dflt : Option tree.NodeId) (bv dv : Option Spec.Node) (ob od : Spec.PTree Spec.Value)
    (hob : Spec.optNode ob = bv) (hod : Spec.optNode od = dv)
    (hg2 : Good toks s2) (hgr : Grow s s2)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hpl : pos.val < toks.val.length) (hi : i.val = pos.val + 1)
    (hlt : pos.val < e.val) (hle : e.val ≤ toks.val.length) (hel : e.val - 1 < toks.val.length)
    (hsol : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hmb : MeansOpt (viewOf s2) bound bv) (hmd : MeansOpt (viewOf s2) dflt dv)
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt0)
      (.ok (.seq [.tok pos.val, ob, od]) e.val)) :
    (do
      let tr ← parser.action.node_range s2 pos i
      parser.action.finish s2
        (tree.NodeKind.TypeParam (tree.TypeParam.TypeVar tr bound dflt)) pos e) ⦃ r4 s4 =>
      AltPost st toks src seeds pos (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt0) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_param pos.val nodes (.alt 0 t) hit)
        s r4 s4 ⦄ := by
  have ht2 := hg2.1
  step with node_range_exact s2 pos i (by rw [ht2]; exact hpl) hi as ⟨tr, htr⟩
  have hnm : Spec.tokSpan (specToks toks) pos.val = specSpan tr := by
    rw [htr, tokspan_eq toks pos.val hpl]
    simp only [specSpan, ht2]
  exact tp_finish st toks src seeds pos e f hr s s2 _ 0
    (fun sp => .typeVar (Spec.tokSpan (specToks toks) pos.val) bv dv sp) _ _ hg2 hgr hmem hms hlt hle hel hsol
    (fun id range hid => by
      have := type_var_means (viewOf s2) id tr bound dflt bv dv range hid hmb hmd
      rw [hnm]
      exact this)
    hev (by rw [(type_param_actions st _ pos.val e.val pos.val ob od).1, hob, hod])

theorem type_var_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .type_param seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hB : RuleSpec st toks src .type_param_bound type_param.parse_type_param_bound y)
    (hD : RuleSpec st toks src .type_param_default type_param.parse_type_param_default y) :
    AltSpec st toks src seeds pos typeVarBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_param pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold typeVarBody
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hkk
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    have hkn : (toks.val[pos.val]'hlt').kind = .Name := by subst ht; exact hkk
    step as ⟨i, hi⟩
    have hip : i.val < toks.val.length := by
      have := next_lt_at he ht hlt hkk (by simp)
      scalar_tac
    refine optCall_spec st toks src seeds .type_param_bound _ y hB _ _ s i he
      (SeedsFit.later hfit (by scalar_tac)) hg hip hml hm hms ?_ ?_
    · intro s1 e g1 g2 hA
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      rw [hi] at hA
      exact lift_tok st _ _ .Name _ [] pos.val f hk' (olr_err st toks src .type_param_bound _ f _ hf _ _ _ e hA)
    · intro val s1 g1 g2 gml g3 g4 g5 g7 g6
      cases val with
      | none =>
        simp only [bind_ok]
        have hev := ev_run g6
        refine optCall_spec st toks src seeds .type_param_default _ y hD _ _ s1 i he
          (SeedsFit.later hfit (by scalar_tac)) g1 hip gml g5 g7 ?_ ?_
        · intro s2 e h1 h2 hA
          refine ⟨h1, g2.trans h2, trivial, trivial, trivial, ?_⟩
          rw [hi] at hev
          rw [hi] at hA
          exact lift_tok st _ _ .Name _ [] pos.val f hk'
            (lift_optref_miss st _ _ .type_param_bound _ _ _ f hev
              (olr_err st toks src .type_param_default _ f _ hf _ _ _ e hA))
        · intro val1 s2 h1 h2 hml2 h3 h4 h5 h7 h6
          rw [hi] at hev
          cases val1 with
          | none =>
            simp only [bind_ok]
            have hev2 := ev_run h6
            rw [hi] at hev2
            refine WP.spec_mono (type_var_leaf st toks src seeds pos i i f hr s s2 none none none none
              (.opt none) (.opt none) rfl rfl h1 (g2.trans h2) h5 h7 hlt' hi (by scalar_tac) (by scalar_tac)
              (by scalar_tac) (by simp [hi, hkn, Spec.isLayoutKind]) (MeansOpt.none _) (MeansOpt.none _) ?_) ?_
            · refine ev_tok_yes st _ _ .Name _ [] pos.val hk' ?_
              refine lift_optref_miss_ev st _ _ .type_param_bound _ _ _ hev ?_
              refine lift_optref_miss_ev st _ _ .type_param_default _ _ _ hev2 ?_
              exact eventually_const (fun n => by rw [SQ_nil]; simp [hi])
            · exact fun _ a => a
          | some hit =>
            obtain ⟨v, e1⟩ := hit
            simp only [bind_ok]
            obtain ⟨dvv, hsa, hmv⟩ := h6
            have hev2 := ev_run hsa
            rw [hi] at hev2
            have hle1 : e1.val ≤ toks.val.length := h3.2.1
            obtain ⟨hs0, hs1, hs2⟩ := h4
            refine WP.spec_mono (type_var_leaf st toks src seeds pos i e1 f hr s s2 none (some v) none
              (some dvv) (.opt none) (.opt (some (.val (.node dvv)))) rfl rfl h1 (g2.trans h2) h5 h7
              hlt' hi (by have := h3.1; scalar_tac) hle1 hs1 hs2 (MeansOpt.none _)
              (MeansOpt.some (hmv)) ?_) ?_
            · refine ev_tok_yes st _ _ .Name _ [] pos.val hk' ?_
              refine lift_optref_miss_ev st _ _ .type_param_bound _ _ _ hev ?_
              refine lift_optref_hit_ev st _ _ .type_param_default _ _ _ _ _ hev2 ?_
              exact eventually_const (fun n => by rw [SQ_nil]; simp)
            · exact fun _ a => a
      | some hit =>
        obtain ⟨v, e1⟩ := hit
        simp only [bind_ok]
        obtain ⟨bvv, hsa, hmv⟩ := g6
        have hev := ev_run hsa
        rw [hi] at hev
        obtain ⟨g31, g32, g33⟩ := g3
        obtain ⟨hs0, hs1, hs2⟩ := g4
        have hlq : e1.val < toks.val.length := lt_of_solid he ⟨hs0, hs1, hs2⟩ g32
        refine optCall_spec st toks src seeds .type_param_default _ y hD _ _ s1 e1 he
          (SeedsFit.later hfit (by scalar_tac)) g1 hlq gml g5 g7 ?_ ?_
        · intro s2 e h1 h2 hA
          refine ⟨h1, g2.trans h2, trivial, trivial, trivial, ?_⟩
          exact lift_tok st _ _ .Name _ [] pos.val f hk'
            (lift_optref_hit st _ _ .type_param_bound _ _ _ _ _ f hev
              (olr_err st toks src .type_param_default _ f _ hf _ _ _ e hA))
        · intro val1 s2 h1 h2 hml2 h3 h4 h5 h7 h6
          cases val1 with
          | none =>
            simp only [bind_ok]
            have hev2 := ev_run h6
            refine WP.spec_mono (type_var_leaf st toks src seeds pos i e1 f hr s s2 (some v) none
              (some bvv) none (.opt (some (.val (.node bvv)))) (.opt none) rfl rfl h1 (g2.trans h2) h5 h7
              hlt' hi (by scalar_tac) g32 hs1 hs2 (MeansOpt.some (hmv.grow h2.2)) (MeansOpt.none _) ?_) ?_
            · refine ev_tok_yes st _ _ .Name _ [] pos.val hk' ?_
              refine lift_optref_hit_ev st _ _ .type_param_bound _ _ _ _ _ hev ?_
              refine lift_optref_miss_ev st _ _ .type_param_default _ _ _ hev2 ?_
              exact eventually_const (fun n => by rw [SQ_nil]; simp)
            · exact fun _ a => a
          | some hit2 =>
            obtain ⟨v2, e2⟩ := hit2
            simp only [bind_ok]
            obtain ⟨dvv, hsa2, hmv2⟩ := h6
            have hev2 := ev_run hsa2
            obtain ⟨hs0', hs1', hs2'⟩ := h4
            refine WP.spec_mono (type_var_leaf st toks src seeds pos i e2 f hr s s2 (some v) (some v2)
              (some bvv) (some dvv) (.opt (some (.val (.node bvv)))) (.opt (some (.val (.node dvv))))
              rfl rfl h1 (g2.trans h2) h5 h7 hlt' hi (by have := h3.1; scalar_tac) h3.2.1 hs1' hs2'
              (MeansOpt.some (hmv.grow h2.2)) (MeansOpt.some hmv2) ?_) ?_
            · refine ev_tok_yes st _ _ .Name _ [] pos.val hk' ?_
              refine lift_optref_hit_ev st _ _ .type_param_bound _ _ _ _ _ hev ?_
              refine lift_optref_hit_ev st _ _ .type_param_default _ _ _ _ _ hev2 ?_
              exact eventually_const (fun n => by rw [SQ_nil]; simp)
            · exact fun _ a => a
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, tpAlt0, Spec.exec, Spec.execSeq,
        kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h))])⟩

end seedbed_python.parser
