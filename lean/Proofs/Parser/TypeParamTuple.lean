import Proofs.Parser.TypeParamVar
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tpAlt1 : Spec.Peg Spec.Rule :=
  .seq [.tok .Star, .tok .Name, .opt (.ref .type_param_starred_default)]

def typeVarTupleBody : RuleFn := fun src state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Star
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Name
    if b1
    then
      let i1 ← pos + 2#usize
      optCall type_param.parse_type_param_starred_default (fun val state1 => do
        let (default_value, «end») ←
          match val with
          | none => ok (none, i1)
          | some hit => ok (some hit.value, hit.«end»)
        let tr ← parser.action.node_range state1 i i1
        parser.action.finish state1
          (tree.NodeKind.TypeParam (tree.TypeParam.TypeVarTuple tr default_value)) pos «end»)
        src state i1 budget
    else
      let r ← parser.no_match tree.NodeId
      ok (r, state)
  else
    let r ← parser.no_match tree.NodeId
    ok (r, state)

theorem type_var_tuple_eq : type_param.type_var_tuple = typeVarTupleBody := by
  funext src s pos x
  unfold type_param.type_var_tuple typeVarTupleBody optCall
  rfl

theorem type_var_tuple_leaf (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos i i1 e : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (dflt : Option tree.NodeId) (dv : Option Spec.Node) (od : Spec.PTree Spec.Value)
    (hod : Spec.optNode od = dv)
    (hg2 : Good toks s2) (hgr : Grow s s2)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (_hpl : pos.val < toks.val.length) (hil : i.val < toks.val.length) (hi1 : i1.val = i.val + 1)
    (hlt : pos.val < e.val) (hle : e.val ≤ toks.val.length) (hel : e.val - 1 < toks.val.length)
    (hsol : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hmd : MeansOpt (viewOf s2) dflt dv)
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt1)
      (.ok (.seq [.tok pos.val, .tok i.val, od]) e.val)) :
    (do
      let tr ← parser.action.node_range s2 i i1
      parser.action.finish s2
        (tree.NodeKind.TypeParam (tree.TypeParam.TypeVarTuple tr dflt)) pos e) ⦃ r4 s4 =>
      AltPost st toks src seeds pos (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt1) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_param pos.val nodes (.alt 1 t) hit)
        s r4 s4 ⦄ := by
  have ht2 := hg2.1
  step with node_range_exact s2 i i1 (by rw [ht2]; exact hil) hi1 as ⟨tr, htr⟩
  have hnm : Spec.tokSpan (specToks toks) i.val = specSpan tr := by
    rw [htr, tokspan_eq toks i.val hil]
    simp only [specSpan, ht2]
  exact tp_finish st toks src seeds pos e f hr s s2 _ 1
    (fun sp => .typeVarTuple (Spec.tokSpan (specToks toks) i.val) dv sp) _ _ hg2 hgr hmem hms hlt hle hel hsol
    (fun id range hid => by
      have := type_var_tuple_means (viewOf s2) id tr dflt dv range hid hmd
      rw [hnm]
      exact this)
    hev (by rw [(type_param_actions st _ pos.val e.val i.val (.opt none) od).2.1 pos.val, hod])

theorem type_var_tuple_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .type_param seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hD : RuleSpec st toks src .type_param_starred_default type_param.parse_type_param_starred_default y) :
    AltSpec st toks src seeds pos typeVarTupleBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tpAlt1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_param pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold typeVarTupleBody
  step with at_kind_spec s pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i, hi⟩
    have hip : i.val < toks.val.length := by
      have := next_lt_at he ht hlt hkk (by simp)
      scalar_tac
    step with at_kind_spec s i .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨bb1, hbb1⟩
    split
    · rename_i hb1
      obtain ⟨hlt1, hkk1⟩ := hbb1.mp hb1
      have hk2' := kindAt_of_at toks s i.val .Name ht hlt1 hkk1
      have hkn : (toks.val[i.val]'hip).kind = .Name := by subst ht; exact hkk1
      step as ⟨i1, hi1⟩
      have hi1l : i1.val < toks.val.length := by
        have := next_lt_at he ht hlt1 hkk1 (by simp)
        scalar_tac
      have hiv : pos.val + 1 = i.val := hi.symm
      have hi1v : i1.val = i.val + 1 := by scalar_tac
      refine optCall_spec st toks src seeds .type_param_starred_default _ y hD _ _ s i1 he
        (SeedsFit.later hfit (by scalar_tac)) hg hi1l hml hm hms ?_ ?_
      · intro s1 e g1 g2 hA
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        rw [hi1v] at hA
        refine lift_tok st _ _ .Star _ [] pos.val f hk' ?_
        rw [hiv]
        exact lift_tok st _ _ .Name _ _ i.val f hk2' (olr_err st toks src .type_param_starred_default _ f _ hf _ _ _ e hA)
      · intro val s1 g1 g2 gml g3 g4 g5 g7 g6
        cases val with
        | none =>
          simp only [bind_ok]
          have hev := ev_run g6
          rw [hi1v] at hev
          refine WP.spec_mono (type_var_tuple_leaf st toks src seeds pos i i1 i1 f hr s s1 none none (.opt none)
            rfl g1 g2 g5 g7 hlt' hip hi1v (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (by simp [hi1v, hkn, Spec.isLayoutKind]) (MeansOpt.none _) ?_) ?_
          · refine ev_tok_yes st _ _ .Star _ [] pos.val hk' ?_
            rw [hiv]
            refine ev_tok_yes st _ _ .Name _ _ i.val hk2' ?_
            refine lift_optref_miss_ev st _ _ .type_param_starred_default _ _ _ hev ?_
            exact eventually_const (fun n => by rw [SQ_nil]; simp [hi1v])
          · exact fun _ a => a
        | some hit =>
          obtain ⟨v, e1⟩ := hit
          simp only [bind_ok]
          obtain ⟨dvv, hsa, hmv⟩ := g6
          have hev := ev_run hsa
          rw [hi1v] at hev
          obtain ⟨hs0, hs1, hs2⟩ := g4
          refine WP.spec_mono (type_var_tuple_leaf st toks src seeds pos i i1 e1 f hr s s1 (some v) (some dvv)
            (.opt (some (.val (.node dvv)))) rfl g1 g2 g5 g7 hlt' hip hi1v
            (by have := g3.1; scalar_tac) g3.2.1 hs1 hs2 (MeansOpt.some hmv) ?_) ?_
          · refine ev_tok_yes st _ _ .Star _ [] pos.val hk' ?_
            rw [hiv]
            refine ev_tok_yes st _ _ .Name _ _ i.val hk2' ?_
            refine lift_optref_hit_ev st _ _ .type_param_starred_default _ _ _ _ _ hev ?_
            exact eventually_const (fun n => by rw [SQ_nil]; simp)
          · exact fun _ a => a
    · rename_i hb1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hn1 : Spec.kindAt (specToks toks) i.val ≠ some .Name :=
        kindAt_of_not_at toks s i.val .Name ht (fun h => hb1 (hbb1.mpr h))
      have hiv : pos.val + 1 = i.val := hi.symm
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        ev_tok_yes st _ _ .Star _ [] pos.val hk' (by
          rw [hiv]
          exact ev_tok_no st _ _ .Name _ _ i.val hn1)⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, tpAlt1, Spec.exec, Spec.execSeq,
        kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))])⟩

end seedbed_python.parser
