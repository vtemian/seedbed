import Proofs.Parser.StringPartContent
import Proofs.Parser.Finish
import Proofs.Parser.ListContent
import Proofs.Parser.FstringBuild
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem any_joined_loop_eq (h32 : U32.max < Usize.max) (parts : Slice tree.NodeId) :
    ∀ (n : Nat) (s : Parser) (ns : List Spec.Node) (index : Usize), parts.length - index.val < n →
      index.val ≤ parts.length → MeansAll (viewOf s) (parts.val.drop index.val) ns →
      string.any_joined_loop s parts index ⦃ b => b = ns.any Spec.isJoined ⦄ := by
  intro n
  induction n with
  | zero => intro s ns index hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s ns index hn hi hnm
    unfold string.any_joined_loop
    dsimp only
    have hl := Slice.len_val parts
    split
    · rename_i hlt
      have hlt' : index.val < parts.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hnm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with shape_of_spec h32 s ni as ⟨sh, hsh⟩
      split
      · rename_i lit uni
        obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
        obtain ⟨c, hc, hn1⟩ := means_constant hnode hmn
        step as ⟨i1, hi1⟩
        step with ih s ns' i1 (by scalar_tac) (by scalar_tac) (by rw [hi1]; exact hm2) as ⟨b, hb⟩
        simp [hns, hn1, Spec.isJoined, hb]
      · rename_i l
        obtain ⟨rr, hnode⟩ := hsh
        obtain ⟨vs', hn1, _⟩ := means_joined hnode hmn
        simp [WP.spec_ok, hns, hn1, Spec.isJoined]
      · obtain ⟨ho1, ho2⟩ := means_other hsh hmn
        step as ⟨i1, hi1⟩
        step with ih s ns' i1 (by scalar_tac) (by scalar_tac) (by rw [hi1]; exact hm2) as ⟨b, hb⟩
        have : Spec.isJoined v1 = false := by
          cases v1 with
          | ext k ch sp =>
            by_cases hk : k = "JoinedStr"
            · subst hk; exact absurd rfl (ho2 ch sp)
            · simp [Spec.isJoined]
          | _ => simp [Spec.isJoined]
        simp [hns, this, hb]
    · rename_i hge
      have hnil : parts.val.drop index.val = [] := List.drop_of_length_le (by scalar_tac)
      rw [hnil] at hnm
      obtain ⟨K, hK⟩ := hnm
      have hns : ns = [] := by
        have := hK K (Nat.le_refl _)
        simpa using this.symm
      subst hns
      simp [WP.spec_ok]

theorem any_joined_eq (h32 : U32.max < Usize.max) (s : Parser) (parts : Slice tree.NodeId)
    (ns : List Spec.Node) (hnm : MeansAll (viewOf s) parts.val ns) :
    string.any_joined s parts ⦃ b => b = ns.any Spec.isJoined ⦄ := by
  unfold string.any_joined
  exact any_joined_loop_eq h32 parts (parts.length + 1) s ns 0#usize (by scalar_tac) (by scalar_tac)
    (by simpa using hnm)

theorem node_range_extra (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (he : e.val ≤ toks.val.length)
    (hsol : pos.val < e.val → ∃ h : e.val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e.val - 1]).kind = false) :
    action.node_range s pos e ⦃ r => specSpan r = Spec.extra (specToks toks) pos.val e.val ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; exact hp
  have hel : e.val ≤ s.tokens.val.length := by rw [ht]; exact he
  unfold action.node_range
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_solid s pos e hel (by rw [ht]; exact hsol) as ⟨c, hc⟩
  rw [extra_eq_solidStop toks pos.val e.val he]
  have htv : s.tokens.val = toks.val := by rw [ht]
  simp only [htv] at ha hc
  simp only [specSpan, ha, hc]
  simp [List.getElem?_eq_getElem hp]

theorem first_constant_content (h32 : U32.max < Usize.max) (s : Parser) (parts : Slice tree.NodeId)
    (a : tree.NodeId) (rest : List tree.NodeId) (hparts : parts.val = a :: rest) (v1 : Spec.Node)
    (hm : Means (viewOf s) a v1) :
    string.first_constant s parts ⦃ r => constantOf r.1 = some (Spec.firstKind v1) ⦄ := by
  unfold string.first_constant
  have hl := Slice.len_val parts
  step as ⟨b, hb⟩
  split
  · rename_i hemp
    have h0 : parts.length = 0 := by rw [← hb]; exact hemp
    have : parts.length = rest.length + 1 := by simp [Slice.length, hparts]
    scalar_tac
  · step as ⟨ni, hni⟩
    have hna : ni = a := by rw [hni]; simp [hparts]
    subst hna
    step with shape_of_spec h32 s ni as ⟨sh, hsh⟩
    split
    · rename_i lit uni
      obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
      obtain ⟨c, hc, hn1⟩ := means_constant hnode hm
      simp only [WP.spec_ok, hn1, Spec.firstKind, hlk]
      exact hc
    · rename_i l
      obtain ⟨rr, hnode⟩ := hsh
      obtain ⟨vs', hn1, _⟩ := means_joined hnode hm
      simp [WP.spec_ok, hn1, Spec.firstKind, constantOf]
    · obtain ⟨ho1, ho2⟩ := means_other hsh hm
      have : Spec.firstKind v1 = .Str := by
        cases v1 with
        | constant c sp => exact absurd rfl (ho1 c sp)
        | _ => rfl
      simp [WP.spec_ok, this, constantOf]

abbrev CSPost (toks : alloc.vec.Vec token.Token) (s : Parser) (src : List Nat) (pos e : Usize)
    (ns : List Spec.Node) (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
    (∀ x, r = .Err x → x = .TooLarge ∧ (viewOf s').Big) ∧
    ∀ x, r = .Ok x → ∃ h, x = some h ∧ h.«end» = e ∧
      Means (viewOf s') h.value (Spec.concatenateStrings src (Spec.extra (specToks toks) pos.val e.val) ns)

theorem concatenate_constants_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : List Nat) (s : Parser) (parts : Slice tree.NodeId) (pos e : Usize) (ns : List Spec.Node)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) (he : e.val ≤ toks.val.length)
    (hsol : pos.val < e.val → ∃ h : e.val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hne : parts.val ≠ []) (hnm : MeansAll (viewOf s) parts.val ns) (hnj : ns.any Spec.isJoined = false) :
    string.concatenate_constants s parts pos e ⦃ r s' => CSPost toks s src pos e ns r s' ⦄ := by
  have hl := Slice.len_val parts
  obtain ⟨a, rest, hparts⟩ := List.exists_cons_of_ne_nil hne
  rw [hparts] at hnm
  obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
  unfold string.concatenate_constants
  dsimp only
  split
  · rename_i h1
    have hlen : parts.length = 1 := by scalar_tac
    have hrest : rest = [] := by
      have : parts.length = rest.length + 1 := by simp [Slice.length, hparts]
      have h0 : rest.length = 0 := by scalar_tac
      exact List.length_eq_zero_iff.mp h0
    subst hrest
    obtain ⟨K, hK⟩ := hm2
    have hns' : ns' = [] := by
      have := hK K (Nat.le_refl _)
      simpa using this.symm
    subst hns'
    step as ⟨ni, hni⟩
    have hna : ni = a := by rw [hni]; simp [hparts]
    subst hna
    step with matched_spec ni e as ⟨r1, hr1⟩
    simp only [CSPost]
    refine ⟨hg, Grow.refl _, trivial, fun x hx => (by rw [hr1] at hx; cases hx), fun x hx => ?_⟩
    rw [hr1] at hx
    cases hx
    refine ⟨⟨ni, e⟩, rfl, rfl, ?_⟩
    have hj1 : Spec.isJoined v1 = false := by
      rw [hns] at hnj; simpa [List.any_cons] using hnj
    simp only [hns, Spec.concatenateStrings, List.any_cons, List.any_nil, hj1, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    exact hm1
  · rename_i h1
    have hlen : parts.length ≠ 1 := by scalar_tac
    have hrest : rest ≠ [] := by
      intro hr0
      subst hr0
      exact hlen (by simp [Slice.length, hparts])
    obtain ⟨b, rest', hr2⟩ := List.exists_cons_of_ne_nil hrest
    step with first_constant_content h32 s parts a rest hparts v1 hm1 as ⟨kind, unicode, hfc⟩
    step with node_range_extra toks s pos e hg hp he hsol as ⟨range, hrange⟩
    step with add_literal_exact toks s { range := range, kind := kind } unicode hg hr as ⟨r1, s1, k1, k2, k3, k4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue val =>
      have hr1 : r1 = .Ok val := by simp [hcf, unbranch]
      rcases k4 with ⟨he1, _⟩ | ⟨id, hid, hid2, hview⟩
      · rw [he1] at hr1; cases hr1
      · rw [hid] at hr1
        cases hr1
        step with matched_spec val e as ⟨r2, hr2'⟩
        simp only [CSPost]
        refine ⟨k1, k2, k3, fun x hx => (by rw [hr2'] at hx; cases hx), fun x hx => ?_⟩
        rw [hr2'] at hx
        cases hx
        refine ⟨⟨val, e⟩, rfl, rfl, ?_⟩
        have hm := str_constant_means (viewOf s) val { range := range, kind := kind } unicode
          (Spec.firstKind v1) hid2 hfc
        rw [← hview] at hm
        have hsp : Spec.concatenateStrings src (Spec.extra (specToks toks) pos.val e.val) ns =
            .constant (Spec.firstKind v1) (Spec.extra (specToks toks) pos.val e.val) := by
          rw [hr2] at hm2
          obtain ⟨v2, ns'', hns', _, _⟩ := hm2.uncons
          rw [hns, hns'] at hnj ⊢
          simp only [Spec.concatenateStrings, hnj, Bool.false_eq_true, ↓reduceIte]
        rw [hsp, ← hrange]
        exact hm
    | Break res =>
      cases res with
      | Ok x => exact nomatch x
      | Err e0 =>
        have e1 : r1 = .Err e0 := by simpa [unbranch] using hcf
        rcases k4 with ⟨he1, hbig⟩ | ⟨id, hid, _⟩
        · step as ⟨r3, hr3⟩
          simp only [resErr] at hr3
          simp only [hr3, CSPost]
          refine ⟨k1, k2, k3, fun x hx => ⟨?_, hbig⟩, fun x hx => (by cases hx)⟩
          cases hx
          rw [he1] at e1; cases e1; rfl
        · rw [hid] at e1; cases e1

theorem cs_break {α : Type} (toks : alloc.vec.Vec token.Token) (s s1 : Parser) (src : List Nat)
    (pos e : Usize) (ns : List Spec.Node) (r : core.result.Result α error.ParseError)
    (h1 : Good toks s1) (h2 : Grow s s1) (hm : s1.memo = s.memo)
    (h3 : ∀ x, r = .Err x → x = .TooLarge ∧ (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => CSPost toks s src pos e ns r1 s' ⦄ := by
  cases res with
  | Ok x => exact nomatch x
  | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3, CSPost]
    refine ⟨h1, h2, hm, fun x hx => ?_, fun x hx => (by cases hx)⟩
    cases hx
    exact h3 e0 e1

theorem concatenate_strings_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (parts : Slice tree.NodeId) (pos e : Usize) (ns : List Spec.Node)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) (he : e.val ≤ toks.val.length)
    (hsol : pos.val < e.val → ∃ h : e.val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hne : parts.val ≠ []) (hnm : MeansAll (viewOf s) parts.val ns) :
    string.concatenate_strings source s parts pos e ⦃ r s' =>
      CSPost toks s (specSrc source) pos e ns r s' ⦄ := by
  unfold string.concatenate_strings
  step with any_joined_eq h32 s parts ns hnm as ⟨b, hb⟩
  split
  · rename_i hjoin
    have hj : ns.any Spec.isJoined = true := by rw [← hb]; exact hjoin
    step with flatten_parts_content h32 toks source s parts ns hg hnm as ⟨r, s1, h1, h2, hm, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break res => exact cs_break toks s s1 _ pos e ns r h1 h2 hm h3 res hcf
    | Continue val =>
      have hr' : r = .Ok val := by simp [hcf, unbranch]
      obtain ⟨h4a, h4b⟩ := h4 val hr'
      have hdv : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
      step with fold_items_content toks s1 (alloc.vec.Vec.deref val) _ h1 hr (by rw [hdv]; exact h4b)
        as ⟨r2, s2, g1, g2, gm, g3, g4⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break res => exact cs_break toks s s2 _ pos e ns r2 g1 (h2.trans g2) (gm.trans hm) g3 res hcf2
      | Continue val2 =>
        have hr2 : r2 = .Ok val2 := by simp [hcf2, unbranch]
        have g4a := g4 val2 hr2
        step with add_list_content toks s2 (alloc.vec.Vec.deref val2) g1 hr as ⟨r3, s3, l1, l2, lm, l4, l5⟩
        step as ⟨cf3, hcf3⟩
        cases cf3 with
        | Break res => exact cs_break toks s s3 _ pos e ns r3 l1 ((h2.trans g2).trans l2) (lm.trans (gm.trans hm)) l4 res hcf3
        | Continue nl =>
          have hr3 : r3 = .Ok nl := by simp [hcf3, unbranch]
          obtain ⟨hv4, hs4, hl4⟩ := l5 nl hr3
          step with finish_extra toks s3 (tree.NodeKind.Expr (tree.Expr.JoinedStr nl)) pos e l1 hr hp he hsol
            as ⟨r5, s5, f1, f2, fm, f4⟩
          have hgrow : Grow s s5 := (((h2.trans g2).trans l2).trans f2)
          have hmemo : s5.memo = s.memo := by rw [fm, lm, gm, hm]
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, range, hv5, hrange⟩
          · simp only [CSPost]
            exact ⟨f1, hgrow, hmemo, fun x hx => ⟨by cases hx; rfl, hbig⟩, fun x hx => (by cases hx)⟩
          · simp only [CSPost]
            refine ⟨f1, hgrow, hmemo, fun x hx => (by cases hx), fun x hx => ?_⟩
            cases hx
            refine ⟨⟨id, e⟩, rfl, rfl, ?_⟩
            have hdv3 : (alloc.vec.Vec.deref val2).val = val2.val := by simp [alloc.vec.Vec.deref]
            have hm3 : MeansAll (viewOf s3) (alloc.vec.Vec.deref val2).val
                (Spec.foldItems (ns.foldl (Spec.partItems (specSrc source)) [])) := by
              rw [hdv3]
              exact g4a.grow l2.2
            obtain ⟨K, hK⟩ := hm3
            have hm4 := hK K (Nat.le_refl _)
            have hid' : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
            have hs : slice (viewOf s3).lists nl.start.val nl.len.val = some (alloc.vec.Vec.deref val2).val := by
              simp only [hv4, hs4, hl4]
              exact slice_append _ _
            have hj2 := fstr_joined_means (viewOf s3) id nl range _ _ K hid' hs hm4
            rw [← hv5] at hj2
            simp only [Spec.concatenateStrings, hj, ↓reduceIte]
            rw [← hrange]
            exact hj2
  · rename_i hjoin
    have hj : ns.any Spec.isJoined = false := by rw [← hb]; simpa using hjoin
    exact concatenate_constants_content h32 toks (specSrc source) s parts pos e ns hg hr hp he hsol hne hnm hj

end seedbed_python.parser
