import Proofs.Parser.StringFold
import Proofs.Parser.StringPlain
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem plain_is_empty_eq (source : Slice U8) (range : text.TextRange) :
    string.plain_is_empty source range ⦃ r =>
      r = Spec.plainIsEmpty (specSrc source) (specSpan range) ⦄ := by
  unfold string.plain_is_empty
  step with prefix_has_eq source range 114#u8 82#u8 as ⟨raw, hraw⟩
  step with content_range_eq source range as ⟨cr, hcr⟩
  step with text_is_empty_eq source cr raw as ⟨b, hb⟩
  simp only [Spec.plainIsEmpty, ← hcr, hb, hraw]

theorem mapM_length_eq {α β : Type} (f : α → Option β) (l : List α) (vs : List β) (h : l.mapM f = some vs) :
    vs.length = l.length := by
  induction l generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons a t ih =>
    cases hfa : f a with
    | none => simp [List.mapM_cons, hfa] at h
    | some b =>
      cases hmt : t.mapM f with
      | none => simp [List.mapM_cons, hfa, hmt] at h
      | some ys =>
        simp only [List.mapM_cons, hfa, hmt] at h
        have := Option.some.inj h
        subst this
        simp [ih ys hmt]

theorem MeansAll.length_eq {l : View} {ids : List tree.NodeId} {vs : List Spec.Node}
    (h : MeansAll l ids vs) : vs.length = ids.length := by
  obtain ⟨K, hK⟩ := h
  exact mapM_length_eq _ _ _ (hK K (Nat.le_refl _))

theorem part_items_other (src : List Nat) (sis : List Spec.Item) (n : Spec.Node)
    (h1 : ∀ c sp, n ≠ .constant c sp) (h2 : ∀ vs sp, n ≠ .ext "JoinedStr" vs sp) :
    Spec.partItems src sis n = sis ++ [Spec.nodeItem n] := by
  cases n with
  | constant c sp => exact absurd rfl (h1 c sp)
  | ext k ch sp =>
    by_cases hk : k = "JoinedStr"
    · subst hk; exact absurd rfl (h2 ch sp)
    · simp [Spec.partItems]
  | _ => simp [Spec.partItems]

abbrev PIPost (toks : alloc.vec.Vec token.Token) (s : Parser) (src : Slice U8) (sis : List Spec.Item)
    (n : Spec.Node) (r : core.result.Result (alloc.vec.Vec string.Item) error.ParseError)
    (s' : Parser) : Prop :=
  PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
    ItemsMean (viewOf s') v.val (Spec.partItems (specSrc src) sis n)) r s'

theorem part_items_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (items : alloc.vec.Vec string.Item) (sis : List Spec.Item)
    (part : tree.NodeId) (n : Spec.Node) (hg : Good toks s)
    (hi : items.val.length ≤ U32.max) (him : ItemsMean (viewOf s) items.val sis)
    (hnm : Means (viewOf s) part n) :
    string.part_items source s items part ⦃ r s' => PIPost toks s source sis n r s' ⦄ := by
  unfold string.part_items
  step as ⟨sh, hsh⟩
  split
  · rename_i lit uni
    obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
    obtain ⟨c, hc, hn⟩ := means_constant hnode hnm
    step with WP.spec_and (room_for_spec h32 toks s part (alloc.vec.Vec.len items) 1#usize hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s part (alloc.vec.Vec.len items) 1#usize)
      as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      step with plain_is_empty_eq source lit.range as ⟨e, he⟩
      step as ⟨v, hv⟩
      simp only [PIPost, PostC]
      refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · simp only [hv, List.length_append, List.length_singleton]
        scalar_tac
      · simp only [hv, hn, Spec.partItems]
        refine ItemsMean.append (him.grow h2.2) (ItemsMean.single ?_)
        refine ⟨by rw [← hn]; exact hnm.grow h2.2, ?_, ?_⟩
        · simp only [he, hlr]
        · simp only []
          exact ⟨by rw [hlk]; exact hc, by rw [hlr]⟩
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf
  · rename_i l
    obtain ⟨rr, hnode⟩ := hsh
    obtain ⟨vs', hn, hmall⟩ := means_joined hnode hnm
    step with list_items_spec h32 s l as ⟨nodes, hn1⟩
    have hnl : nodes.val.length ≤ U32.max := by
      rw [hn1]
      simp only [List.length_take]
      scalar_tac
    step with WP.spec_and (room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes) hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes))
      as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      have hcap : items.val.length + (alloc.vec.Vec.deref nodes).length ≤ Usize.max := by
        simp only [vec_deref_length]
        scalar_tac
      have hdv : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref]
      have hm2 : MeansAll (viewOf s1) (alloc.vec.Vec.deref nodes).val vs' := by
        rw [hdv, hn1]; exact hmall.grow h2.2
      step with nodes_items_content h32 s1 items sis (alloc.vec.Vec.deref nodes) vs' (him.grow h2.2) hcap hm2
        as ⟨w, hw⟩
      simp only [PIPost, PostC]
      refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · have hdl := vec_deref_length nodes
        have hlw := hw.1
        have hl2 := hm2.length_eq
        have hl3 := him.1
        simp only [List.length_append, List.length_map] at hlw
        scalar_tac
      · simp only [hn, Spec.partItems]
        exact hw
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf
  · rename_i hother
    obtain ⟨ho1, ho2⟩ := means_other hsh hnm
    step with WP.spec_and (room_for_spec h32 toks s part (alloc.vec.Vec.len items) 1#usize hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s part (alloc.vec.Vec.len items) 1#usize)
      as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      step with node_item_content h32 s1 part n (hnm.grow h2.2) as ⟨it, hit⟩
      step as ⟨w, hw⟩
      simp only [PIPost, PostC]
      refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · simp only [hw, List.length_append, List.length_singleton]
        scalar_tac
      · rw [part_items_other _ _ _ ho1 ho2, hw]
        exact ItemsMean.append (him.grow h2.2) (ItemsMean.single hit)
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf

abbrev FPost (toks : alloc.vec.Vec token.Token) (s : Parser) (src : Slice U8) (sis : List Spec.Item)
    (ns : List Spec.Node) (r : core.result.Result (alloc.vec.Vec string.Item) error.ParseError)
    (s' : Parser) : Prop :=
  PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
    ItemsMean (viewOf s') v.val (ns.foldl (Spec.partItems (specSrc src)) sis)) r s'

theorem flatten_parts_loop_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (parts : Slice tree.NodeId) :
    ∀ (n : Nat) (s : Parser) (items : alloc.vec.Vec string.Item) (sis : List Spec.Item)
      (ns : List Spec.Node) (index : Usize), parts.length - index.val < n → index.val ≤ parts.length →
      Good toks s → items.val.length ≤ U32.max → ItemsMean (viewOf s) items.val sis →
      MeansAll (viewOf s) (parts.val.drop index.val) ns →
      string.flatten_parts_loop source s parts items index ⦃ r s' => FPost toks s source sis ns r s' ⦄ := by
  intro n
  induction n with
  | zero => intro s items sis ns index hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s items sis ns index hn hi hg hv him hnm
    unfold string.flatten_parts_loop
    dsimp only
    have hl := Slice.len_val parts
    split
    · rename_i hlt
      have hlt' : index.val < parts.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hnm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with part_items_content h32 toks source s items sis ni v1 hg hv him hmn as ⟨r, s1, h1, h2, hm, h3, h4⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Continue v =>
        have hr' : r = .Ok v := by simp [hcf, unbranch]
        obtain ⟨h4a, h4b⟩ := h4 v hr'
        step as ⟨i1, hi1⟩
        have hm2' : MeansAll (viewOf s1) (parts.val.drop i1.val) ns' := by
          rw [hi1]
          exact hm2.grow h2.2
        step with ih s1 v _ ns' i1 (by scalar_tac) (by scalar_tac) h1 h4a h4b hm2' as ⟨r2, s2, k1, k2, km, k3, k4⟩
        refine ⟨k1, Grow.trans h2 k2, km.trans hm, k3, fun x hx => ?_⟩
        obtain ⟨k4a, k4b⟩ := k4 x hx
        refine ⟨k4a, ?_⟩
        rw [hns]
        exact k4b
      | Break res => exact room_break_d toks s s1 _ r h1 h2 hm h3 res hcf
    · rename_i hge
      have hnil : parts.val.drop index.val = [] := List.drop_of_length_le (by scalar_tac)
      rw [hnil] at hnm
      obtain ⟨K, hK⟩ := hnm
      have hns : ns = [] := by
        have := hK K (Nat.le_refl _)
        simpa using this.symm
      subst hns
      simp only [WP.spec_ok, WP.uncurry']
      exact ⟨hg, Grow.refl _, rfl, fun _ h => (by cases h), fun v h => by cases h; exact ⟨hv, him⟩⟩

theorem flatten_parts_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (parts : Slice tree.NodeId) (ns : List Spec.Node)
    (hg : Good toks s) (hnm : MeansAll (viewOf s) parts.val ns) :
    string.flatten_parts source s parts ⦃ r s' =>
      PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
        ItemsMean (viewOf s') v.val (ns.foldl (Spec.partItems (specSrc source)) [])) r s' ⦄ := by
  unfold string.flatten_parts
  exact flatten_parts_loop_content h32 toks source parts (parts.length + 1) s
    (alloc.vec.Vec.new string.Item) [] ns 0#usize (by scalar_tac) (by scalar_tac) hg (by simp)
    (ItemsMean.nil _) (by simpa using hnm)

end seedbed_python.parser
