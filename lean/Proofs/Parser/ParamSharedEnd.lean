import Proofs.Parser.ParamParamsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .parameters seeds pos.val)
    (hS : SpecG toks src .star_etc parameter.parse_star_etc x) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (plain : Sequence) (wd : parameter.PairSequence)
    (hs : SolidEnd toks wd.«end».val) (hlt : pos.val < wd.«end».val)
    (hsz : plain.items.val.length + wd.items.val.length + pos.val ≤ wd.«end».val)

include hr hf he hp hfit hS hg hml hm hms hs hlt hsz

private theorem dp_shared_end (F : Nat → Option (Spec.Res Spec.Value)) (i : Nat)
    (acc : List (Spec.PTree Spec.Value)) (pl : List Spec.Node)
    (prs : List (Spec.Node × Option Spec.Node))
    (hpl : MeansAll (viewOf s) plain.items.val pl)
    (hpr : MeansPairs (viewOf s) wd.items.val prs)
    (hact : ∀ q d, Spec.pythonGrammar.action (specSrc src) (specToks toks) .parameters pos.val q
      (.alt i (.seq (acc ++ [d]))) =
      .node (Spec.argumentsNode (Spec.extra (specToks toks) pos.val q) [] [] [] pl prs d))
    (hok : ∀ r, Eventually (fun n => SQ (specSrc src) (specToks toks) n
      [.opt (.ref .star_etc)] acc wd.«end».val) r → Eventually F r)
    (hnone : SQ (specSrc src) (specToks toks) f [.opt (.ref .star_etc)] acc wd.«end».val = none →
      F f = none) :
    parameter.shared_end src s pos x (plain, wd) ⦃ r s' =>
      AltPost toks src seeds pos F f (fun nodes t hit =>
        ActQ (specSrc src) (specToks toks) .parameters pos.val nodes (.alt i t) hit) s r s' ∧
      r ≠ .Ok none ⦄ := by
  unfold parameter.shared_end
  step with dp_optional_star_etc_spec toks src seeds x f hf he wd.«end» (solidEnd_lt he hs)
    (fit_ge hfit (by decide) hlt.le) hS s hg hml hm hms as ⟨r2, s2, k1, k2, k3⟩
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
      refine ⟨⟨k1, k2, trivial, trivial, trivial, ?_⟩, by simp⟩
      cases e with
      | InvalidSyntax _ => exact hok _ (k3 acc)
      | TooDeep _ => exact hnone (k3 acc)
      | TooLarge => exact k3
  | Continue star =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨m1, m2, m3, m4, m5, m6, d, hd, hev⟩ := k3
    have hsol : SolidEnd toks star.«end».val := by
      rcases m3 with h | h
      · rw [h]; exact hs
      · exact h
    simp only []
    step with dp_params_finish toks src s2 ⟨alloc.vec.Vec.new tree.NodeId, none,
      plain.items, wd.items, star.star_etc⟩ pos star.«end» k1 hr hp (by scalar_tac) m2 hsol
      (by simp [partsSz, slashOptSz, alloc.vec.Vec.new]; scalar_tac) i
      (.seq (acc ++ [d])) [] [] pl [] prs d (hact _ d)
      (MeansAll.nil _) ⟨MeansAll.nil _, MeansPairs.nil _⟩ (hpl.grow k2.2) (hpr.grow k2.2) hd
      as ⟨r3, s3, n1, n2, n3, n4⟩
    rcases n4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hq⟩
    · exact ⟨⟨n1, k2.trans n2, trivial, trivial, trivial, hbig⟩, by simp⟩
    · exact ⟨⟨n1, k2.trans n2, ⟨by scalar_tac, m2, hid⟩, ⟨by scalar_tac, by scalar_tac, hsol.2.2⟩,
        ⟨by rw [n3]; exact MemoCorrect.grow m4 n2.2, by rw [n3]; exact m5⟩,
        .seq (acc ++ [d]), hok _ (hev acc), hq⟩, by simp⟩

theorem dp_shared_end_two (a : Spec.PTree Spec.Value) (rest ys : List (Spec.PTree Spec.Value))
    (hnd : IterAns (StepN src toks .param_no_default) toks.val.length [] pos.val
      (.ok (.list (a :: rest)) plain.«end».val))
    (hwd : IterAns (StepN src toks .param_with_default) toks.val.length [] plain.«end».val
      (.ok (.list ys) wd.«end».val))
    (hpl : MeansAll (viewOf s) plain.items.val (Spec.nodesOf (a :: rest)))
    (hpr : MeansPairs (viewOf s) wd.items.val (Spec.pairsOf ys)) :
    parameter.shared_end src s pos x (plain, wd) ⦃ r s' =>
      AltPost toks src seeds pos (fun n => cx (specSrc src) (specToks toks) pos.val n dp_paramsAlt2) f
        (fun nodes t hit => ActQ (specSrc src) (specToks toks) .parameters pos.val nodes
          (.alt 2 t) hit) s r s' ∧ r ≠ .Ok none ⦄ := by
  refine dp_shared_end toks src seeds hr pos x f hf he hp hfit hS s hg hml hm hms plain wd hs hlt hsz
    _ 2 [.list (a :: rest), .list ys] _ _ hpl hpr
    (fun q d => (dp_params_action _ _ _ _).2.2.1 (a :: rest) ys d) ?_ ?_
  · intro r h
    exact ev_plus_ok src toks _ [.star (.ref .param_with_default), .opt (.ref .star_etc)] []
      _ _ _ _ r hnd (ev_star_ok src toks _ [.opt (.ref .star_etc)] [.list (a :: rest)] _ _ _ r hwd h)
  · intro h
    exact none_plus_after src toks _ [.star (.ref .param_with_default), .opt (.ref .star_etc)] []
      _ _ f _ _ hnd (none_star_after src toks _ [.opt (.ref .star_etc)] [.list (a :: rest)] _ _ f _ hwd h)

theorem dp_shared_end_three (a : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hwd : IterAns (StepN src toks .param_with_default) toks.val.length [] pos.val
      (.ok (.list (a :: rest)) wd.«end».val))
    (hpl : MeansAll (viewOf s) plain.items.val [])
    (hpr : MeansPairs (viewOf s) wd.items.val (Spec.pairsOf (a :: rest))) :
    parameter.shared_end src s pos x (plain, wd) ⦃ r s' =>
      AltPost toks src seeds pos (fun n => cx (specSrc src) (specToks toks) pos.val n dp_paramsAlt3) f
        (fun nodes t hit => ActQ (specSrc src) (specToks toks) .parameters pos.val nodes
          (.alt 3 t) hit) s r s' ∧ r ≠ .Ok none ⦄ := by
  refine dp_shared_end toks src seeds hr pos x f hf he hp hfit hS s hg hml hm hms plain wd hs hlt hsz
    _ 3 [.list (a :: rest)] _ _ hpl hpr
    (fun q d => (dp_params_action _ _ _ _).2.2.2.1 (a :: rest) d) ?_ ?_
  · intro r h
    exact ev_plus_ok src toks _ [.opt (.ref .star_etc)] [] _ _ _ _ r hwd h
  · intro h
    exact none_plus_after src toks _ [.opt (.ref .star_etc)] [] _ _ f _ _ hwd h

end

end seedbed_python.parser
