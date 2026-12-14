import Proofs.Parser.PrimaryCallDef
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def optKR (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q' => SQ st src toks n rest (acc ++ [.opt (some t)]) q'
  | .fail => SQ st src toks n rest (acc ++ [.opt none]) q
  | .cutFail => SQ st src toks n rest (acc ++ [.opt none]) q
  | .error => some .error

theorem sq_opt_ref (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n (.opt (.ref N) :: rest) acc q =
      (Spec.run (Spec.grammar st) src toks n [] q N).bind (optKR st src toks n rest acc q) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  cases hx : Spec.run (Spec.grammar st) src toks n [] q N with
  | none => rfl
  | some res => cases res <;> simp [optKR, Spec.optRes, SQ, Spec.Peg.isCut]

theorem opt_ref_none_ev (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    {X : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) .fail)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) q) X) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc q) X := by
  simp only [sq_opt_ref]
  exact eventually_bind hev h

theorem opt_ref_some_ev (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q q' : Nat)
    (t : Spec.PTree Spec.Value) {X : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) (.ok t q'))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q') X) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc q) X := by
  simp only [sq_opt_ref]
  exact eventually_bind hev h

theorem action_call_args (st : Spec.Stubs) (toks : List Spec.Tok) (p q k1 k2 : Nat) (a : Spec.Node)
    (xs ks : List Spec.Node) :
    (Spec.grammar st).action src toks .primary p q
      (.alt 2 (.seq [.val (.node a), .tok k1, .opt (some (.val (.args xs ks))), .tok k2])) =
      .node (.call a xs ks (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction]

theorem action_call_none (st : Spec.Stubs) (toks : List Spec.Tok) (p q k1 k2 : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .primary p q
      (.alt 2 (.seq [.val (.node a), .tok k1, .opt none, .tok k2])) =
      .node (.call a [] [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction]

theorem call_rest_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (F : Nat → Option (Spec.Res Spec.Value)) (left : Hit tree.NodeId) (lv : Spec.Node)
    (mid : Option (Spec.PTree Spec.Value)) (after : Usize) (args kws : alloc.vec.Vec tree.NodeId)
    (ids kids : List tree.NodeId) (avs kvs : List Spec.Node)
    (hg1 : Good toks s2) (hgrow : Grow s s2)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hmv : Means (viewOf s2) left.value lv)
    (hargs : (alloc.vec.Vec.deref args).val = ids) (hkws : (alloc.vec.Vec.deref kws).val = kids)
    (hma : MeansAll (viewOf s2) ids avs) (hmk : MeansAll (viewOf s2) kids kvs)
    (hpos : pos.val ≤ after.val)
    (hAct : ∀ q, (Spec.grammar st).action (specSrc src) (specToks toks) .primary pos.val q
      (.alt 2 (.seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val])) =
        .node (.call lv avs kvs (Spec.extra (specToks toks) pos.val q)))
    (hlink : ∀ X, Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Rpar]
      [.val (.node lv), .tok left.«end».val, .opt mid] after.val) X → Eventually F X) :
    callRest left pos args kws after s2 ⦃ r s' => AltPost st toks src seeds pos F f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 2 t) hit) s r s' ⦄ := by
  unfold callRest
  have ht2 := hg1.1
  step with at_kind_spec s2 after .Rpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
  split
  · rename_i hb2
    obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
    have hk2' := kindAt_of_at toks s2 after.val .Rpar ht2 hlt2 hk2
    have hlt2' : after.val < toks.val.length := by rw [← ht2]; exact hlt2
    have hkn : (toks.val[after.val]'hlt2').kind = .Rpar := by
      simp only [← ht2]; exact hk2
    have hEv : Eventually F (.ok (.seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val])
        (after.val + 1)) :=
      hlink _ (eventually_const (fun n => by simp [SQ_tok, hk2', SQ_nil]))
    refine addTwo_spec toks s2 _ _ _ (fun r s' => AltPost st toks src seeds pos F f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 2 t) hit) s r s')
      hg1 hr ?_ ?_
    · intro val2 val3 s4 k1 k2 k3 k4 k5 k6 k7 k8
      step as ⟨i1, hi1⟩
      have hlt3 : pos.val < i1.val := by scalar_tac
      have hle : i1.val ≤ toks.val.length := by scalar_tac
      step with finish_range toks s4 (.Expr (.Call left.value val2 val3)) pos i1 k1 hr hlt3 hle as
        ⟨r5, s5, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, hgrow.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
      · have hi1' : i1.val - 1 = after.val := by scalar_tac
        have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
          simp only [hi1']
          rw [hkn]
          rfl
        have hsub : (viewOf s2).Sub (viewOf s4) := k2.2
        have hsl := slice_two (viewOf s2).lists ids kids
        have ha : slice (viewOf s4).lists val2.start.val val2.len.val = some ids := by
          rw [k5, k6, k4, hargs, hkws]
          exact hsl.1
        have hk : slice (viewOf s4).lists val3.start.val val3.len.val = some kids := by
          rw [k7, k8, k4, hargs, hkws]
          exact hsl.2
        have hcm := call_means (viewOf s4) id left.value val2 val3 ⟨(toks.val[pos.val]).range.start,
          (toks.val[i1.val - 1]).range.«end»⟩ lv avs kvs ids kids hid (hmv.grow hsub) ha hk
          (hma.grow hsub) (hmk.grow hsub)
        have hEv' : Eventually F (.ok (.seq [.val (.node lv), .tok left.«end».val, .opt mid,
            .tok after.val]) i1.val) := by
          rw [hi1]
          exact hEv
        refine ⟨f1, hgrow.trans (k2.trans f2), ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨by scalar_tac, hel, hs2⟩,
          ⟨by rw [f3, k3]; exact MemoCorrect.grow hm (hsub.trans f2.2), by rw [f3, k3]; exact hms⟩,
          .seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val], hEv',
          ⟨.call lv avs kvs (Spec.extra (specToks toks) pos.val i1.val), hAct _, ?_⟩⟩
        rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, hn]
        exact hcm
    · intro s' h1' h2' h3'
      exact ⟨h1', hgrow.trans h2', trivial, trivial, trivial, h3'⟩
  · rename_i hb2
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    refine ⟨hg1, hgrow, trivial, trivial, ⟨hm, hms⟩, hlink _ (eventually_const (fun n => ?_))⟩
    have hn := kindAt_of_not_at toks s2 _ _ ht2 (fun h => hb2 (hbb2.mpr h))
    simp only [SQ_tok, hn, ↓reduceIte]

end seedbed_python.parser
