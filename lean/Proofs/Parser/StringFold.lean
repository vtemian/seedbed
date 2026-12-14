import Proofs.Parser.StringJoined
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ItemMeans (v : View) (it : string.Item) (si : Spec.Item) : Prop :=
  Means v it.node si.node ∧ it.empty = si.empty ∧
    (match it.literal, si.lit with
     | none, none => True
     | some l, some (c, sp) => constantOf l.kind = some c ∧ specSpan l.range = sp
     | _, _ => False)

def ItemsMean (v : View) (its : List string.Item) (sis : List Spec.Item) : Prop :=
  its.length = sis.length ∧ ∀ i (h1 : i < its.length) (_h2 : i < sis.length), ItemMeans v its[i] sis[i]

theorem ItemMeans.grow {v v' : View} {it : string.Item} {si : Spec.Item} (h : ItemMeans v it si)
    (hs : v.Sub v') : ItemMeans v' it si :=
  ⟨h.1.grow hs, h.2.1, h.2.2⟩

theorem ItemsMean.nil (v : View) : ItemsMean v [] [] :=
  ⟨rfl, fun _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩

theorem ItemsMean.grow {v v' : View} {its : List string.Item} {sis : List Spec.Item}
    (h : ItemsMean v its sis) (hs : v.Sub v') : ItemsMean v' its sis :=
  ⟨h.1, fun i h1 h2 => (h.2 i h1 h2).grow hs⟩

theorem ItemsMean.append {v : View} {a b : List string.Item} {c d : List Spec.Item}
    (h1 : ItemsMean v a c) (h2 : ItemsMean v b d) : ItemsMean v (a ++ b) (c ++ d) := by
  refine ⟨by simp [h1.1, h2.1], fun i hi1 hi2 => ?_⟩
  by_cases hlt : i < a.length
  · have hlt' : i < c.length := by rw [← h1.1]; exact hlt
    have := h1.2 i hlt hlt'
    simpa [List.getElem_append_left hlt, List.getElem_append_left hlt'] using this
  · have hge : a.length ≤ i := Nat.le_of_not_lt hlt
    have hge' : c.length ≤ i := by rw [← h1.1]; exact hge
    have hb : i - a.length < b.length := by
      simp only [List.length_append] at hi1; scalar_tac
    have hd : i - c.length < d.length := by
      simp only [List.length_append] at hi2; scalar_tac
    have := h2.2 (i - a.length) hb (by rw [← h2.1]; exact hb)
    simp only [List.getElem_append_right hge, List.getElem_append_right hge']
    have e : i - c.length = i - a.length := by rw [← h1.1]
    simpa [e] using this

theorem ItemsMean.single {v : View} {a : string.Item} {c : Spec.Item} (h : ItemMeans v a c) :
    ItemsMean v [a] [c] :=
  ⟨rfl, fun i h1 _ => by
    have : i = 0 := by simp at h1; scalar_tac
    subst this; exact h⟩

theorem node_item_content (h32 : U32.max < Usize.max) (s : Parser) (ni : tree.NodeId) (n : Spec.Node)
    (hnm : Means (viewOf s) ni n) :
    string.node_item s ni ⦃ it => ItemMeans (viewOf s) it (Spec.nodeItem n) ⦄ := by
  unfold string.node_item
  step with shape_of_spec h32 s ni as ⟨sh, hsh⟩
  split
  · rename_i lit uni
    obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
    obtain ⟨c, hc, hn⟩ := means_constant hnode hnm
    subst hn
    simp only [WP.spec_ok]
    refine ⟨hnm, rfl, ?_⟩
    simp only [Spec.nodeItem, Spec.litOf]
    exact ⟨by rw [hlk]; exact hc, by rw [hlr]⟩
  · rename_i l
    obtain ⟨rr, hnode⟩ := hsh
    obtain ⟨vs, hn, _⟩ := means_joined hnode hnm
    subst hn
    simp only [WP.spec_ok]
    refine ⟨hnm, rfl, ?_⟩
    simp only [Spec.nodeItem, Spec.litOf]
  · obtain ⟨ho1, ho2⟩ := means_other hsh hnm
    simp only [WP.spec_ok]
    have : Spec.litOf n = none := by
      cases n with
      | constant c sp => exact absurd rfl (ho1 c sp)
      | _ => rfl
    refine ⟨hnm, rfl, ?_⟩
    simp only [Spec.nodeItem, this]


theorem nodes_items_loop_content (h32 : U32.max < Usize.max) (nodes : Slice tree.NodeId) :
    ∀ (n : Nat) (s : Parser) (items : alloc.vec.Vec string.Item) (sis : List Spec.Item)
      (index : Usize) (ns : List Spec.Node), nodes.length - index.val < n → index.val ≤ nodes.length →
      ItemsMean (viewOf s) items.val sis → items.val.length + (nodes.length - index.val) ≤ Usize.max →
      MeansAll (viewOf s) (nodes.val.drop index.val) ns →
      string.nodes_items_loop s nodes items index ⦃ r =>
        ItemsMean (viewOf s) r.val (sis ++ ns.map Spec.nodeItem) ⦄ := by
  intro n
  induction n with
  | zero => intro s items sis index ns hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s items sis index ns hn hi him hcap hnm
    unfold string.nodes_items_loop
    dsimp only
    have hl := Slice.len_val nodes
    split
    · rename_i hlt
      have hlt' : index.val < nodes.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hnm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with node_item_content h32 s ni v1 hmn as ⟨it, hit⟩
      step as ⟨items1, hitems1⟩
      step as ⟨index1, hindex1⟩
      have hm2' : MeansAll (viewOf s) (nodes.val.drop index1.val) ns' := by
        rw [hindex1]; exact hm2
      have him1 : ItemsMean (viewOf s) items1.val (sis ++ [Spec.nodeItem v1]) := by
        rw [hitems1]; exact him.append (ItemsMean.single hit)
      step with ih s items1 (sis ++ [Spec.nodeItem v1]) index1 ns' (by scalar_tac) (by scalar_tac)
        him1 (by simp only [hitems1, List.length_append, List.length_singleton]; scalar_tac) hm2' as ⟨r, hr⟩
      rw [hns]
      simpa using hr
    · rename_i hge
      have hnil : nodes.val.drop index.val = [] := List.drop_of_length_le (by scalar_tac)
      rw [hnil] at hnm
      obtain ⟨K, hK⟩ := hnm
      have hns : ns = [] := by
        have := hK K (Nat.le_refl _)
        simpa using this.symm
      subst hns
      simpa using him

theorem nodes_items_content (h32 : U32.max < Usize.max) (s : Parser) (items : alloc.vec.Vec string.Item)
    (sis : List Spec.Item) (nodes : Slice tree.NodeId) (ns : List Spec.Node)
    (him : ItemsMean (viewOf s) items.val sis) (hcap : items.val.length + nodes.length ≤ Usize.max)
    (hnm : MeansAll (viewOf s) nodes.val ns) :
    string.nodes_items s items nodes ⦃ r => ItemsMean (viewOf s) r.val (sis ++ ns.map Spec.nodeItem) ⦄ := by
  unfold string.nodes_items
  exact nodes_items_loop_content h32 nodes (nodes.length + 1) s items sis 0#usize ns (by scalar_tac)
    (by scalar_tac) him (by scalar_tac) (by simpa using hnm)


theorem ItemsMean.lit {v : View} {its : List string.Item} {sis : List Spec.Item}
    (h : ItemsMean v its sis) (i : Nat) (hi : i < its.length) :
    (its[i]'hi).literal.isSome = ((sis[i]?).bind Spec.Item.lit).isSome := by
  have hi2 : i < sis.length := h.1 ▸ hi
  have h3 := (h.2 i hi hi2).2.2
  simp only [List.getElem?_eq_getElem hi2, Option.bind_some]
  revert h3
  cases a : (its[i]'hi).literal <;> cases b : (sis[i]'hi2).lit <;> simp_all

theorem ItemsMean.empty {v : View} {its : List string.Item} {sis : List Spec.Item}
    (h : ItemsMean v its sis) (i : Nat) (hi : i < its.length) :
    (its[i]'hi).empty = (sis[i]'(h.1 ▸ hi)).empty :=
  (h.2 i hi (h.1 ▸ hi)).2.1

theorem run_end_loop_loop_eq (items : Slice string.Item) (sis : List Spec.Item) (v : View)
    (hm : ItemsMean v items.val sis) :
    ∀ (n : Nat) (e : Usize) (f : Nat), items.length - e.val < n → e.val ≤ items.length →
      items.length - e.val ≤ f →
      string.run_end_loop_loop items e ⦃ r => r.val = Spec.runEndLoop sis f e.val ⦄ := by
  have hl := Slice.len_val items
  have hlen := hm.1
  intro n
  induction n with
  | zero => intro e f hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro e f hn he hf
    unfold string.run_end_loop_loop
    dsimp only
    split
    · rename_i hlt
      have hlt' : e.val < items.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      have hb := hm.lit e.val hlt'
      cases f with
      | zero => scalar_tac
      | succ f =>
        simp only [Spec.runEndLoop]
        have hit : i1 = items.val[e.val]'hlt' := by rw [hi1]
        by_cases hsome : i1.literal.isSome = true
        · have hs2 : ((sis[e.val]?).bind Spec.Item.lit).isSome = true := by
            rw [← hb, ← hit]; exact hsome
          have hlt2 : e.val < sis.length := by scalar_tac
          simp only [hlt2, hs2, decide_true, Bool.and_self, ↓reduceIte]
          simp only [hsome, ↓reduceIte]
          step as ⟨end1, hend1⟩
          step with ih end1 f (by scalar_tac) (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
          rw [hr, hend1]
        · have hs2 : ((sis[e.val]?).bind Spec.Item.lit).isSome = false := by
            rw [← hb, ← hit]; simpa using hsome
          simp only [hs2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          simp only [hsome, Bool.false_eq_true, ↓reduceIte]
          simp only [WP.spec_ok]
    · rename_i hge
      cases f with
      | zero => simp only [WP.spec_ok, Spec.runEndLoop]
      | succ f =>
        simp only [Spec.runEndLoop]
        have : ¬ e.val < sis.length := by scalar_tac
        simp only [this, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]


theorem run_end_eq (items : Slice string.Item) (sis : List Spec.Item) (v : View)
    (hm : ItemsMean v items.val sis) (f : Usize) (hf : f.val < items.length) :
    string.run_end items f ⦃ r => r.val = Spec.runEnd sis f.val ⦄ := by
  have hl := Slice.len_val items
  have hlen := hm.1
  unfold string.run_end
  step as ⟨e, he⟩
  step as ⟨i, hi⟩
  have hf' : f.val < items.val.length := by scalar_tac
  have hb := hm.lit f.val hf'
  have hit : i = items.val[f.val]'hf' := by rw [hi]
  simp only [Spec.runEnd]
  cases hlit : i.literal with
  | none =>
    have : ((sis[f.val]?).bind Spec.Item.lit).isNone = true := by
      have h2 : ((sis[f.val]?).bind Spec.Item.lit).isSome = false := by
        rw [← hb, ← hit, hlit]; rfl
      simpa using h2
    simp only [this, ↓reduceIte, WP.spec_ok]
    scalar_tac
  | some l =>
    have : ((sis[f.val]?).bind Spec.Item.lit).isNone = false := by
      have h2 : ((sis[f.val]?).bind Spec.Item.lit).isSome = true := by
        rw [← hb, ← hit, hlit]; rfl
      simpa using h2
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have := run_end_loop_loop_eq items sis v hm (items.length - e.val + 1) e sis.length (by scalar_tac)
      (by scalar_tac) (by scalar_tac)
    refine WP.spec_mono this ?_
    intro r hr
    rw [hr]
    have : e.val = f.val + 1 := by scalar_tac
    rw [this]

theorem all_empty_loop_eq (items : Slice string.Item) (sis : List Spec.Item) (v : View)
    (hm : ItemsMean v items.val sis) (t : Usize) (ht : t.val ≤ items.length) :
    ∀ (n : Nat) (index : Usize), t.val - index.val < n →
      string.all_empty_loop items t index ⦃ r =>
        r = ((sis.drop index.val).take (t.val - index.val)).all Spec.Item.empty ⦄ := by
  have hl := Slice.len_val items
  have hlen := hm.1
  intro n
  induction n with
  | zero => intro index hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro index hn
    unfold string.all_empty_loop
    split
    · rename_i hlt
      have hlt' : index.val < items.val.length := by scalar_tac
      have hlt2 : index.val < sis.length := by scalar_tac
      step as ⟨i, hi⟩
      have hb := hm.empty index.val hlt'
      have hit : i = items.val[index.val]'hlt' := by rw [hi]
      have hcons : (sis.drop index.val).take (t.val - index.val) =
          sis[index.val] :: (sis.drop (index.val + 1)).take (t.val - index.val - 1) := by
        rw [List.drop_eq_getElem_cons hlt2]
        obtain ⟨k, hk⟩ : ∃ k, t.val - index.val = k + 1 := ⟨t.val - index.val - 1, by scalar_tac⟩
        rw [hk, List.take_succ_cons]
        congr 2
      by_cases hemp : i.empty = true
      · simp only [hemp, ↓reduceIte]
        step as ⟨index1, hindex1⟩
        step with ih index1 (by scalar_tac) as ⟨r, hr⟩
        rw [hr, hcons, List.all_cons, hindex1]
        have : (sis[index.val]'hlt2).empty = true := by rw [← hb, ← hit]; exact hemp
        have e2 : t.val - (index.val + 1) = t.val - index.val - 1 := by scalar_tac
        simp [this, e2]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rw [hcons, List.all_cons]
        have : (sis[index.val]'hlt2).empty = false := by
          rw [← hb, ← hit]; simpa using hemp
        simp [this]
    · rename_i hge
      simp only [WP.spec_ok]
      have : t.val - index.val = 0 := by scalar_tac
      simp [this]

theorem all_empty_eq (items : Slice string.Item) (sis : List Spec.Item) (v : View)
    (hm : ItemsMean v items.val sis) (f t : Usize) (ht : t.val ≤ items.length) :
    string.all_empty items f t ⦃ r => r = Spec.allEmpty sis f.val t.val ⦄ := by
  unfold string.all_empty
  exact all_empty_loop_eq items sis v hm t ht (t.val - f.val + 1) f (by scalar_tac)


theorem fold_run_content (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice string.Item)
    (sis : List Spec.Item) (f t : Usize) (values : alloc.vec.Vec tree.NodeId) (vs : List Spec.Node)
    (hg : Good toks s) (hr : Room toks) (hf : f.val < t.val) (ht : t.val ≤ items.length)
    (hv : values.val.length ≤ f.val) (hm : ItemsMean (viewOf s) items.val sis)
    (hvm : MeansAll (viewOf s) values.val vs) :
    string.fold_run s items f t values ⦃ r s' =>
      PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) => v.val.length ≤ t.val ∧
        MeansAll (viewOf s') v.val (Spec.foldRun sis f.val t.val vs)) r s' ⦄ := by
  have hl := Slice.len_val items
  have hlen := hm.1
  have hf' : f.val < items.val.length := by scalar_tac
  have hf2 : f.val < sis.length := by scalar_tac
  obtain ⟨hmn, hem, hlitm⟩ := hm.2 f.val hf' hf2
  unfold string.fold_run
  step as ⟨first, hfirst⟩
  have hfe : first = items.val[f.val]'hf' := by rw [hfirst]
  rw [← hfe] at hmn hem hlitm
  simp only [Spec.foldRun, List.getElem?_eq_getElem hf2]
  cases hfl : first.literal with
  | none =>
    cases hsl : (sis[f.val]'hf2).lit with
    | none =>
      step as ⟨values1, hv1⟩
      simp only [PostC]
      refine ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · simp only [hv1, List.length_append, List.length_singleton]; scalar_tac
      · rw [hv1]
        exact MeansAll.append hvm (MeansAll.single hmn)
    | some p => rw [hfl, hsl] at hlitm; exact hlitm.elim
  | some fl =>
    obtain ⟨k, fsp, hsl⟩ : ∃ k fsp, (sis[f.val]'hf2).lit = some (k, fsp) := by
      cases hsl : (sis[f.val]'hf2).lit with
      | none => rw [hfl, hsl] at hlitm; exact hlitm.elim
      | some p => exact ⟨p.1, p.2, rfl⟩
    rw [hfl, hsl] at hlitm
    obtain ⟨hck, hfsp⟩ := hlitm
    rw [hsl]
    step with all_empty_eq items sis (viewOf s) hm f t ht as ⟨b, hb⟩
    split
    · rename_i hbt
      simp only [WP.spec_ok, WP.uncurry', PostC]
      refine ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨by scalar_tac, ?_⟩
      have : Spec.allEmpty sis f.val t.val = true := by rw [← hb]; exact hbt
      simpa [this] using hvm
    · rename_i hbf
      have hbf' : Spec.allEmpty sis f.val t.val = false := by rw [← hb]; simpa using hbf
      simp only [hbf', Bool.false_eq_true, ↓reduceIte]
      step as ⟨i, hi⟩
      split
      · rename_i heq
        step as ⟨values1, hv1⟩
        simp only [PostC]
        refine ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun x hx => ?_⟩
        cases hx
        have heq' : t.val = f.val + 1 := by scalar_tac
        refine ⟨?_, ?_⟩
        · simp only [hv1, List.length_append, List.length_singleton]; scalar_tac
        · simp only [heq', ↓reduceIte, hv1]
          exact MeansAll.append hvm (MeansAll.single hmn)
      · rename_i hne
        have hne' : ¬ t.val = f.val + 1 := by scalar_tac
        simp only [hne', ↓reduceIte]
        step as ⟨i1, hi1⟩
        have hi1' : i1.val < items.val.length := by scalar_tac
        have hi1s : i1.val < sis.length := by scalar_tac
        step as ⟨last, hlast⟩
        have hle : last = items.val[i1.val]'hi1' := by rw [hlast]
        obtain ⟨_, _, hlm⟩ := hm.2 i1.val hi1' hi1s
        rw [← hle] at hlm
        have hi1v : i1.val = t.val - 1 := by scalar_tac
        simp only [← hi1v, List.getElem?_eq_getElem hi1s, Option.bind_some]
        cases hll : last.literal with
        | none =>
          have hlsp : (sis[i1.val]'hi1s).lit = none := by
            cases hq : (sis[i1.val]'hi1s).lit with
            | none => rfl
            | some p => rw [hll, hq] at hlm; exact hlm.elim
          have hstop : fl.range.end.val = fl.range.end.val := rfl
          simp only [hlsp]
          simp only [bind_ok]
          step with add_literal_exact toks s _ first.unicode hg hr as ⟨r1, s1, k1, k2, k3, k4⟩
          step as ⟨cf, hcf⟩
          cases cf with
          | Continue val =>
            have hr1 : r1 = .Ok val := by simp [hcf, unbranch]
            rcases k4 with ⟨he, _⟩ | ⟨nid, hid, hid2, hview⟩
            · rw [he] at hr1; cases hr1
            · rw [hid] at hr1
              cases hr1
              step as ⟨w, hw⟩
              simp only [PostC]
              refine ⟨k1, k2, k3, fun _ h => (by cases h), fun x hx => ?_⟩
              cases hx
              refine ⟨?_, ?_⟩
              · simp only [hw, List.length_append, List.length_singleton]; scalar_tac
              · have hm0 := str_constant_means (viewOf s) val ⟨⟨fl.range.start, fl.range.end⟩, fl.kind⟩ first.unicode k hid2 (by simpa using hck)
                rw [← hview] at hm0
                simp only [hw]
                simp only [specSpan] at hm0 hfsp
                rw [← hfsp]
                exact MeansAll.append (hvm.grow k2.2) (MeansAll.single hm0)
          | Break res =>
            cases res with
            | Ok x => exact nomatch x
            | Err e0 =>
              have e1 : r1 = .Err e0 := by simpa [unbranch] using hcf
              rcases k4 with ⟨he, hbig⟩ | ⟨nid, hid, _⟩
              · step as ⟨r3, hr3⟩
                simp only [resErr] at hr3
                simp only [hr3, PostC]
                exact ⟨k1, k2, k3, fun e he' => ⟨by cases he'; rw [he] at e1; cases e1; rfl, hbig⟩, fun v hv' => (by cases hv')⟩
              · rw [hid] at e1; cases e1
        | some ll =>
          obtain ⟨k2', lsp, hlsp⟩ : ∃ k lsp, (sis[i1.val]'hi1s).lit = some (k, lsp) := by
            cases hq : (sis[i1.val]'hi1s).lit with
            | none => rw [hll, hq] at hlm; exact hlm.elim
            | some p => exact ⟨p.1, p.2, rfl⟩
          rw [hll, hlsp] at hlm
          simp only [hlsp]
          have hstop : ll.range.end.val = lsp.stop := by rw [← hlm.2]; rfl
          simp only [bind_ok]
          step with add_literal_exact toks s _ first.unicode hg hr as ⟨r1, s1, k1, k2, k3, k4⟩
          step as ⟨cf, hcf⟩
          cases cf with
          | Continue val =>
            have hr1 : r1 = .Ok val := by simp [hcf, unbranch]
            rcases k4 with ⟨he, _⟩ | ⟨nid, hid, hid2, hview⟩
            · rw [he] at hr1; cases hr1
            · rw [hid] at hr1
              cases hr1
              step as ⟨w, hw⟩
              simp only [PostC]
              refine ⟨k1, k2, k3, fun _ h => (by cases h), fun x hx => ?_⟩
              cases hx
              refine ⟨?_, ?_⟩
              · simp only [hw, List.length_append, List.length_singleton]; scalar_tac
              · have hm0 := str_constant_means (viewOf s) val ⟨⟨fl.range.start, ll.range.end⟩, fl.kind⟩ first.unicode k hid2 (by simpa using hck)
                rw [← hview] at hm0
                simp only [hw]
                simp only [specSpan] at hm0 hfsp
                rw [← hfsp, ← hstop]
                exact MeansAll.append (hvm.grow k2.2) (MeansAll.single hm0)
          | Break res =>
            cases res with
            | Ok x => exact nomatch x
            | Err e0 =>
              have e1 : r1 = .Err e0 := by simpa [unbranch] using hcf
              rcases k4 with ⟨he, hbig⟩ | ⟨nid, hid, _⟩
              · step as ⟨r3, hr3⟩
                simp only [resErr] at hr3
                simp only [hr3, PostC]
                exact ⟨k1, k2, k3, fun e he' => ⟨by cases he'; rw [he] at e1; cases e1; rfl, hbig⟩, fun v hv' => (by cases hv')⟩
              · rw [hid] at e1; cases e1

theorem fold_items_loop_content (toks : alloc.vec.Vec token.Token) (items : Slice string.Item)
    (sis : List Spec.Item) (hr : Room toks) :
    ∀ (n : Nat) (s : Parser) (values : alloc.vec.Vec tree.NodeId) (vs : List Spec.Node)
      (index : Usize) (fuel : Nat), items.length - index.val < n → Good toks s →
      values.val.length ≤ index.val → MeansAll (viewOf s) values.val vs →
      ItemsMean (viewOf s) items.val sis → items.length - index.val ≤ fuel →
      string.fold_items_loop s items values index ⦃ r s' =>
        PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) =>
          MeansAll (viewOf s') v.val (Spec.foldItemsLoop sis fuel index.val vs)) r s' ⦄ := by
  intro n
  induction n with
  | zero => intro s values vs index fuel hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s values vs index fuel hn hg hv hvm him hfuel
    have hl := Slice.len_val items
    have hlen := him.1
    unfold string.fold_items_loop
    dsimp only
    split
    · rename_i hlt
      cases fuel with
      | zero => scalar_tac
      | succ fuel =>
        have hlt2 : index.val < sis.length := by scalar_tac
        simp only [Spec.foldItemsLoop, hlt2, ↓reduceIte]
        step with WP.spec_and (run_end_spec items index (by scalar_tac))
          (run_end_eq items sis (viewOf s) him index (by scalar_tac)) as ⟨e, he1, he2, he⟩
        step with fold_run_content toks s items sis index e values vs hg hr (by scalar_tac)
          (by scalar_tac) hv him hvm as ⟨r, s1, h1, h2, hm, h3, h4⟩
        step as ⟨cf, hcf⟩
        cases cf with
        | Continue val =>
          have hr' : r = .Ok val := by simp [hcf, unbranch]
          obtain ⟨h4a, h4b⟩ := h4 val hr'
          step with ih s1 val _ e fuel (by scalar_tac) h1 h4a h4b (him.grow h2.2) (by scalar_tac)
            as ⟨r2, s2, k1, k2, km, k3, k4⟩
          rw [← he]
          exact ⟨k1, Grow.trans h2 k2, km.trans hm, k3, k4⟩
        | Break res => exact room_break_d toks s s1 _ r h1 h2 hm h3 res hcf
    · rename_i hge
      simp only [WP.spec_ok, WP.uncurry', PostC]
      refine ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      cases fuel with
      | zero => simpa [Spec.foldItemsLoop] using hvm
      | succ fuel =>
        have : ¬ index.val < sis.length := by scalar_tac
        simpa [Spec.foldItemsLoop, this] using hvm

theorem fold_items_content (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice string.Item)
    (sis : List Spec.Item) (hg : Good toks s) (hr : Room toks)
    (him : ItemsMean (viewOf s) items.val sis) :
    string.fold_items s items ⦃ r s' =>
      PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) =>
        MeansAll (viewOf s') v.val (Spec.foldItems sis)) r s' ⦄ := by
  have hl := Slice.len_val items
  have hlen := him.1
  unfold string.fold_items
  have := fold_items_loop_content toks items sis hr (items.length + 1) s (alloc.vec.Vec.new tree.NodeId)
    [] 0#usize sis.length (by scalar_tac) hg (by simp) (MeansAll.nil _) him (by scalar_tac)
  simpa [Spec.foldItems] using this

end seedbed_python.parser
