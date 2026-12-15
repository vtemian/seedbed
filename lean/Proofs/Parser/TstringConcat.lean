import Proofs.Parser.TstringHelpers
import Proofs.Parser.StringConcat
import Proofs.Parser.StarSingle
import Proofs.Parser.TstringWhole
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem template_list_content (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) :
    action.template_list s id ⦃ o =>
      (∀ l, o = some l → ∃ r, (viewOf s).nodes[id.val]? = some ⟨.Expr (.TemplateStr l), r⟩) ∧
      (o = none → ∀ l r, (viewOf s).nodes[id.val]? ≠ some ⟨.Expr (.TemplateStr l), r⟩) ⦄ := by
  unfold action.template_list
  step with widen_spec h32 as ⟨index, hi⟩
  split
  · rename_i hge
    have hnone : (viewOf s).nodes[id.val]? = none := by
      apply List.getElem?_eq_none
      show s.arena.nodes.val.length ≤ id.val
      scalar_tac
    simp [hnone]
  · rename_i hlt
    step as ⟨n, hn⟩
    have hv : (viewOf s).nodes[id.val]? = some n := by
      show s.arena.nodes.val[id.val]? = some n
      rw [List.getElem?_eq_getElem (by scalar_tac)]
      simp only [hn, ← hi]
    rcases n with ⟨kind, range⟩
    cases kind <;> rename_i k <;> cases k
    all_goals simp [hv]

theorem means_template {v : View} {id : tree.NodeId} {l : tree.NodeList} {r : text.TextRange}
    {n : Spec.Node}
    (hn : v.nodes[id.val]? = some ⟨.Expr (.TemplateStr l), r⟩) (hm : Means v id n) :
    ∃ vs, n = .ext "TemplateStr" vs (specSpan r) ∧
      MeansAll v ((v.lists.drop l.start.val).take l.len.val) vs := by
  obtain ⟨k, hk⟩ := hm
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    simp only [meaning, hn] at hk
    cases hs : slice v.lists l.start.val l.len.val with
    | none => simp [hs] at hk
    | some ids =>
      simp only [hs, Option.bind_some] at hk
      cases hq : ids.mapM (meaning v k) with
      | none => simp [hq] at hk
      | some vs =>
        simp only [hq, Option.map_some, Option.some.injEq] at hk
        have hids : ids = (v.lists.drop l.start.val).take l.len.val := by
          unfold slice at hs
          split at hs
          · exact (Option.some.inj hs).symm
          · cases hs
        refine ⟨vs, hk.symm, k, fun K' hK' => ?_⟩
        rw [← hids]
        exact listMapM_le (fun a => meaning_le_gen (View.Sub.refl v) k K' hK' a) ids vs hq

theorem means_not_template {v : View} {id : tree.NodeId} {n : Spec.Node}
    (hs : ∀ l r, v.nodes[id.val]? ≠ some ⟨.Expr (.TemplateStr l), r⟩) (hm : Means v id n) :
    ∀ vs sp, n ≠ .ext "TemplateStr" vs sp := by
  obtain ⟨k, hk⟩ := hm
  intro vs sp heq
  subst heq
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    unfold meaning at hk
    cases hn : v.nodes[id.val]? with
    | none => simp [hn] at hk
    | some nd =>
      obtain ⟨kind, rng⟩ := nd
      simp only [hn] at hk
      cases kind with
      | Expr e =>
        cases e with
        | TemplateStr l => exact absurd hn (hs l rng)
        | _ => simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]
      | Mod m => cases m; all_goals simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]
      | Stmt m => cases m; all_goals simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]
      | TypeParam m => cases m; all_goals simp_all [Option.bind_eq_some_iff]
      | Pattern m => cases m; all_goals simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]
      | _ => simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem template_part_items_other (sis : List Spec.Item) (n : Spec.Node)
    (h : ∀ vs sp, n ≠ .ext "TemplateStr" vs sp) :
    Spec.templatePartItems sis n = sis ++ [Spec.nodeItem n] := by
  cases n with
  | ext k ch sp =>
    by_cases hk : k = "TemplateStr"
    · subst hk; exact absurd rfl (h ch sp)
    · simp [Spec.templatePartItems]
  | _ => simp [Spec.templatePartItems]

abbrev TPPost (toks : alloc.vec.Vec token.Token) (s : Parser) (sis : List Spec.Item) (n : Spec.Node)
    (r : core.result.Result (alloc.vec.Vec string.Item) error.ParseError) (s' : Parser) : Prop :=
  PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
    ItemsMean (viewOf s') v.val (Spec.templatePartItems sis n)) r s'

theorem template_part_items_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (items : alloc.vec.Vec string.Item) (sis : List Spec.Item) (part : tree.NodeId)
    (n : Spec.Node) (hg : Good toks s) (hi : items.val.length ≤ U32.max)
    (him : ItemsMean (viewOf s) items.val sis) (hm : Means (viewOf s) part n) :
    string.template_part_items s items part ⦃ r s' => TPPost toks s sis n r s' ⦄ := by
  unfold string.template_part_items
  step with template_list_content h32 s part as ⟨o, ho, ho2⟩
  cases o with
  | none =>
    have hnt := means_not_template (ho2 rfl) hm
    step with singleton_seq_content part as ⟨nodes, hn⟩
    step with WP.spec_and (room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes) hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s part (alloc.vec.Vec.len items)
      (alloc.vec.Vec.len nodes)) as ⟨r, s1, h1, h2, h3, h4, hm1, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      have hcap : items.val.length + (alloc.vec.Vec.deref nodes).length ≤ Usize.max := by
        simp only [vec_deref_length]
        scalar_tac
      have hnm : MeansAll (viewOf s1) (alloc.vec.Vec.deref nodes).val [n] := by
        have hdv : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref]
        rw [hdv, hn]
        exact MeansAll.single (hm.grow h2.2)
      step with nodes_items_content h32 s1 items sis (alloc.vec.Vec.deref nodes) [n] (him.grow h2.2) hcap hnm
        as ⟨v, hv⟩
      simp only [TPPost, PostC]
      refine ⟨h1, h2, hm1, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · have h1' := hv.1
        have hnl : nodes.val.length = 1 := by simp [hn]
        have hil : items.val.length = sis.length := him.1
        simp only [alloc.vec.Vec.length] at h4'
        simp only [List.length_append, List.length_singleton, List.length_map] at h1'
        scalar_tac
      · rw [template_part_items_other _ _ hnt]
        simpa using hv
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm1 htl h3 res hcf
  | some l =>
    obtain ⟨rr, hnode⟩ := ho l rfl
    obtain ⟨vs', hn1, hmall⟩ := means_template hnode hm
    step with list_items_spec h32 s l as ⟨more, hn2⟩
    have hnl : more.val.length ≤ U32.max := by
      rw [hn2]
      simp only [List.length_take]
      scalar_tac
    step with WP.spec_and (room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len more) hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s part (alloc.vec.Vec.len items)
      (alloc.vec.Vec.len more)) as ⟨r, s1, h1, h2, h3, h4, hm1, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      have hcap : items.val.length + (alloc.vec.Vec.deref more).length ≤ Usize.max := by
        simp only [vec_deref_length]
        scalar_tac
      have hdv : (alloc.vec.Vec.deref more).val = more.val := by simp [alloc.vec.Vec.deref]
      have hnm : MeansAll (viewOf s1) (alloc.vec.Vec.deref more).val vs' := by
        rw [hdv, hn2]
        exact hmall.grow h2.2
      step with nodes_items_content h32 s1 items sis (alloc.vec.Vec.deref more) vs' (him.grow h2.2) hcap hnm
        as ⟨v, hv⟩
      simp only [TPPost, PostC]
      refine ⟨h1, h2, hm1, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · have h1' := hv.1
        have hil : items.val.length = sis.length := him.1
        have hle := MeansAll.length_eq hnm
        simp only [alloc.vec.Vec.length] at h4'
        simp only [List.length_append, List.length_map] at h1'
        simp only [hdv] at hle
        scalar_tac
      · rw [hn1]
        simpa [Spec.templatePartItems] using hv
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm1 htl h3 res hcf

theorem template_items_loop_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (parts : Slice tree.NodeId) :
    ∀ (n : Nat) (s : Parser) (items : alloc.vec.Vec string.Item) (sis : List Spec.Item) (ns : List Spec.Node)
      (index : Usize), parts.length - index.val < n → index.val ≤ parts.length → Good toks s →
      items.val.length ≤ U32.max → ItemsMean (viewOf s) items.val sis →
      MeansAll (viewOf s) (parts.val.drop index.val) ns →
      string.template_items_loop s parts items index ⦃ r s' =>
        PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
          ItemsMean (viewOf s') v.val (ns.foldl Spec.templatePartItems sis)) r s' ⦄ := by
  intro n
  induction n with
  | zero => intro s items sis ns index hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s items sis ns index hn hi hg hv him hnm
    unfold string.template_items_loop
    dsimp only
    have hl := Slice.len_val parts
    split
    · rename_i hlt
      have hlt' : index.val < parts.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hnm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with template_part_items_content h32 toks s items sis ni v1 hg hv him hmn
        as ⟨r, s1, h1, h2, hm, h3, h4⟩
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
      have hns : ns = [] := by
        have := MeansAll.length_eq hnm
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hns
      simp only [WP.spec_ok, WP.uncurry', PostC]
      exact ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun v h => by cases h; exact ⟨hv, him⟩⟩

theorem template_items_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (parts : Slice tree.NodeId) (ns : List Spec.Node) (hg : Good toks s)
    (hnm : MeansAll (viewOf s) parts.val ns) :
    string.template_items s parts ⦃ r s' =>
      PostC toks s (fun (v : alloc.vec.Vec string.Item) (s' : Parser) => v.val.length ≤ U32.max ∧
        ItemsMean (viewOf s') v.val (ns.foldl Spec.templatePartItems [])) r s' ⦄ := by
  unfold string.template_items
  exact template_items_loop_content h32 toks parts (parts.length + 1) s (alloc.vec.Vec.new string.Item) [] ns
    0#usize (by scalar_tac) (by scalar_tac) hg (by simp) (ItemsMean.nil _) (by simpa using hnm)

abbrev TCPost (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (ns : List Spec.Node) (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
    (∀ x, r = .Err x → x = .TooLarge ∧ (viewOf s').Big) ∧
    ∀ x, r = .Ok x → ∃ h, x = some h ∧ h.«end» = e ∧
      Means (viewOf s') h.value (Spec.concatenateTemplates (Spec.extra (specToks toks) pos.val e.val) ns)

theorem cs_break_t {α : Type} (toks : alloc.vec.Vec token.Token) (s s1 : Parser)
    (pos e : Usize) (ns : List Spec.Node) (r : core.result.Result α error.ParseError)
    (h1 : Good toks s1) (h2 : Grow s s1) (hm : s1.memo = s.memo)
    (h3 : ∀ x, r = .Err x → x = .TooLarge ∧ (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => TCPost toks s pos e ns r1 s' ⦄ := by
  cases res with
  | Ok x => exact nomatch x
  | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3, TCPost]
    refine ⟨h1, h2, hm, fun x hx => ?_, fun x hx => (by cases hx)⟩
    cases hx
    exact h3 e0 e1

theorem concatenate_tstrings_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (parts : Slice tree.NodeId) (pos e : Usize) (ns : List Spec.Node)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) (he : e.val ≤ toks.val.length)
    (hsol : pos.val < e.val → ∃ h : e.val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hnm : MeansAll (viewOf s) parts.val ns) :
    string.concatenate_tstrings s parts pos e ⦃ r s' => TCPost toks s pos e ns r s' ⦄ := by
  unfold string.concatenate_tstrings
  step with template_items_content h32 toks s parts ns hg hnm as ⟨r, s1, h1, h2, hm, h3, h4⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break res => exact cs_break_t toks s s1 pos e ns r h1 h2 hm h3 res hcf
  | Continue val =>
    have hr' : r = .Ok val := by simp [hcf, unbranch]
    obtain ⟨h4a, h4b⟩ := h4 val hr'
    have hdv : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
    step with fold_items_content toks s1 (alloc.vec.Vec.deref val) _ h1 hr (by rw [hdv]; exact h4b)
      as ⟨r2, s2, g1, g2, gm, g3, g4⟩
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Break res => exact cs_break_t toks s s2 pos e ns r2 g1 (h2.trans g2) (gm.trans hm) g3 res hcf2
    | Continue val2 =>
      have hr2 : r2 = .Ok val2 := by simp [hcf2, unbranch]
      have g4a := g4 val2 hr2
      step with add_list_content toks s2 (alloc.vec.Vec.deref val2) g1 hr as ⟨r3, s3, l1, l2, lm, l4, l5⟩
      step as ⟨cf3, hcf3⟩
      cases cf3 with
      | Break res => exact cs_break_t toks s s3 pos e ns r3 l1 ((h2.trans g2).trans l2) (lm.trans (gm.trans hm)) l4 res hcf3
      | Continue nl =>
        have hr3 : r3 = .Ok nl := by simp [hcf3, unbranch]
        obtain ⟨hv4, hs4, hl4⟩ := l5 nl hr3
        step with finish_extra toks s3 (tree.NodeKind.Expr (tree.Expr.TemplateStr nl)) pos e l1 hr hp he hsol
          as ⟨r5, s5, f1, f2, fm, f4⟩
        have hgrow : Grow s s5 := (((h2.trans g2).trans l2).trans f2)
        have hmemo : s5.memo = s.memo := by rw [fm, lm, gm, hm]
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, range, hv5, hrange⟩
        · simp only [TCPost]
          exact ⟨f1, hgrow, hmemo, fun x hx => ⟨by cases hx; rfl, hbig⟩, fun x hx => (by cases hx)⟩
        · simp only [TCPost]
          refine ⟨f1, hgrow, hmemo, fun x hx => (by cases hx), fun x hx => ?_⟩
          cases hx
          refine ⟨⟨id, e⟩, rfl, rfl, ?_⟩
          have hdv3 : (alloc.vec.Vec.deref val2).val = val2.val := by simp [alloc.vec.Vec.deref]
          have hm3 : MeansAll (viewOf s3) (alloc.vec.Vec.deref val2).val
              (Spec.foldItems (ns.foldl Spec.templatePartItems [])) := by
            rw [hdv3]
            exact g4a.grow l2.2
          obtain ⟨K, hK⟩ := hm3
          have hm4 := hK K (Nat.le_refl _)
          have hid' : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
          have hs : slice (viewOf s3).lists nl.start.val nl.len.val = some (alloc.vec.Vec.deref val2).val := by
            simp only [hv4, hs4, hl4]
            exact slice_append _ _
          have hj2 := tmpl_means (viewOf s3) id nl range _ _ K hid' hs hm4
          rw [← hv5] at hj2
          rw [← hrange]
          exact hj2

end seedbed_python.parser
