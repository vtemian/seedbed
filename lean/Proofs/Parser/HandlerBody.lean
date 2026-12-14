import Proofs.Parser.WithItem
import Proofs.Parser.BranchSpec
import Proofs.Parser.CompoundAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MeansOpt (l : View) (t : Option tree.NodeId) (tv : Option Spec.Node) : Prop :=
  ∃ k, t.mapM (meaning l k) = some tv

theorem MeansOpt.grow {l l' : View} {t : Option tree.NodeId} {tv : Option Spec.Node}
    (h : MeansOpt l t tv) (hp : l.Sub l') : MeansOpt l' t tv := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, optionMapM_le (fun a => meaning_le hp k a) t tv hk⟩

theorem MeansOpt.none (l : View) : MeansOpt l none none := ⟨0, rfl⟩

theorem MeansOpt.some {l : View} {t : tree.NodeId} {tv : Spec.Node} (h : Means l t tv) :
    MeansOpt l (some t) (some tv) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simp [hk]⟩

theorem handler_means (l : View) (id : tree.NodeId) (t : Option tree.NodeId)
    (n : Option text.TextRange) (bl : tree.NodeList) (range : text.TextRange)
    (tv : Option Spec.Node) (bs : List Spec.Node) (bids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length) (ht : t.mapM (meaning l k) = some tv)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids)
    (hb : bids.mapM (meaning l k) = some bs) :
    Means (l.push ⟨.ExceptHandler (.ExceptHandler t n bl), range⟩) id
      (.exceptHandler tv (n.map specSpan) bs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.ExceptHandler (.ExceptHandler t n bl), range⟩
  have ht' : t.mapM (meaning ⟨l.nodes ++ [⟨.ExceptHandler (.ExceptHandler t n bl), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some tv :=
    optionMapM_le (fun a => meaning_le hsub k a) t tv ht
  have hb' : bids.mapM (meaning ⟨l.nodes ++ [⟨.ExceptHandler (.ExceptHandler t n bl), range⟩], l.lists,
      l.ops, l.olists, l.ids⟩ k) = some bs :=
    listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsb, Option.bind_some, ht', hb']
  rfl

theorem handler_body_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (R : Spec.Rule) (pos x : Usize) (f : Nat)
    (hf : f ≤ x.val / 2) (t : Option tree.NodeId) (nm : Option text.TextRange) (q : Usize)
    (hfitB : SeedsFit .block seeds q.val) (hq : q.val < toks.val.length) (hpq : pos.val < q.val)
    (tv : Option Spec.Node) (nv : Option Spec.Span) (hnm : nm.map specSpan = nv)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (acc : List (Spec.PTree Spec.Value)) (i : Nat)
    (hact : ∀ (bs : List Spec.Node) (p e : Nat),
      (Spec.grammar st).action (specSrc src) (specToks toks) R p e
        (.alt i (.seq (acc ++ [.val (.nodes bs)]))) =
        .node (.exceptHandler tv nv bs (Spec.extra (specToks toks) p e)))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmt : MeansOpt (viewOf s) t tv) :
    compound.handler_body src s pos x (t, nm, q) ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.ref .block] acc q.val) f
        (fun nodes tr hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i tr) hit)
        s r s' ⦄ := by
  unfold compound.handler_body
  step with hB seeds s q he hfitB hg hq hml hm hms as ⟨r1, s1, hh⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hh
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
      refine ⟨c1, c2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_ref_error st _ _ .block _ _ _ (ev_run c6)
      | TooDeep o =>
        exact ev_ref_none st _ _ .block _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf c6))
      | TooLarge => exact c6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨c1, c2, trivial, trivial, ⟨c5, c7⟩, ev_ref_fail st _ _ .block _ _ _ (ev_run c6)⟩
    | some body =>
      simp only []
      obtain ⟨bs, hsa, hmb⟩ := c6
      obtain ⟨c31, c32, c33, c34⟩ := c3
      step with add_list_content toks s1 (alloc.vec.Vec.deref body.value) c1 hr as
        ⟨r2, s2, d1, d2, d3, d4, d5⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e' =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          obtain ⟨he', hbig⟩ := d4 e' rfl
          subst he'
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨d1, c2.trans d2, trivial, trivial, trivial, ?_⟩
          exact hbig
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        simp only []
        obtain ⟨e2, st2, ln2⟩ := d5 val1 rfl
        step with finish_solid_range toks s2 (.ExceptHandler (.ExceptHandler t nm val1)) pos body.«end» d1 hr as
          ⟨r4, s4, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
        · exact ⟨f1, c2.trans (d2.trans f2), trivial, trivial, trivial, hbig⟩
        · refine ⟨f1, c2.trans (d2.trans f2), ⟨by scalar_tac, c32, ?_⟩, c4,
            ⟨by rw [f3, d3]; exact MemoCorrect.grow c5 d2.2 |>.grow f2.2, by rw [f3, d3]; exact c7⟩,
            .seq (acc ++ [.val (.nodes bs)]), ?_, ?_⟩
          · have := congrArg (fun v : View => v.nodes.length) hv
            simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
            show id.val < s4.arena.nodes.val.length
            rw [hid]
            scalar_tac
          · exact ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run hsa) (eventually_const (fun n => rfl))
          · refine ⟨.exceptHandler tv nv bs (Spec.extra (specToks toks) pos.val body.«end».val),
              hact bs _ _, ?_⟩
            obtain ⟨k1, hk1⟩ := hmt.grow (c2.trans d2).2
            obtain ⟨K2, hK2⟩ := hmb
            have hsub : (viewOf s).Sub (viewOf s2) := (c2.trans d2).2
            have hK : ∃ K, k1 ≤ K ∧ K2 ≤ K := ⟨max k1 K2, by scalar_tac, by scalar_tac⟩
            obtain ⟨K, hK1, hK2'⟩ := hK
            have mt := optionMapM_le (fun a => meaning_le_gen (View.Sub.refl (viewOf s2)) k1 K hK1 a) t tv hk1
            have mb := listMapM_le (fun a => meaning_le_gen d2.2 K2 K hK2' a) _ _
              (hK2 K2 (Nat.le_refl _))
            have el2 : (viewOf s2).lists = (viewOf s1).lists ++ body.value.val := by
              rw [e2]; simp [alloc.vec.Vec.deref]
            have sb : slice (viewOf s2).lists val1.start.val val1.len.val = some body.value.val := by
              rw [st2, ln2, el2]
              have hdl : (alloc.vec.Vec.deref body.value).val.length = body.value.val.length := by
                simp [alloc.vec.Vec.deref]
              rw [hdl]
              exact slice_append _ _
            have hnode : id.val = (viewOf s2).nodes.length := by simpa [viewOf, treeView] using hid
            have := handler_means (viewOf s2) id t nm val1 ⟨a, c⟩ tv bs body.value.val K hnode mt sb mb
            rw [hv]
            have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val body.«end».val := by
              rw [extra_eq_solidStop toks pos.val body.«end».val c32]
              have ht3 : s2.tokens.val = toks.val := by rw [d1.1]
              simp only [ht3] at ha hc
              simp only [specSpan, ha, hc]
            rw [hsp, hnm] at this
            exact this

end seedbed_python.parser
