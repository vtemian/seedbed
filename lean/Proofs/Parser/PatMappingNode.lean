import Proofs.Parser.PatMappingLeaf
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem present_nodes_eq (items : Slice (Option tree.NodeId)) :
    pattern.present_nodes items ⦃ v => v.val = items.val.filterMap id ⦄ := by
  unfold pattern.present_nodes
  step with present_nodes_loop_eq items (alloc.vec.Vec.new tree.NodeId) 0#usize (by simp [alloc.vec.Vec.new])
    as ⟨v, hv⟩
  simpa [alloc.vec.Vec.new] using hv

def omm (l : View) (K : Nat) (o : Option tree.NodeId) : Option (Option Spec.Node) :=
  o.mapM (meaning l K)

theorem omm_none (l : View) (K : Nat) : omm l K none = some none := rfl

theorem omm_some (l : View) (K : Nat) (n : tree.NodeId) :
    omm l K (some n) = (meaning l K n).map some := rfl

theorem present_mapM' (l : View) (K : Nat) : ∀ (ids : List (Option tree.NodeId)) (ks : List (Option Spec.Node)),
    ids.mapM (omm l K) = some ks →
    (ids.filterMap id).mapM (meaning l K) = some (Spec.presentNodes ks)
  | [], ks, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [Spec.presentNodes]
  | o :: rest, ks, h => by
    rw [List.mapM_cons] at h
    cases hr : rest.mapM (omm l K) with
    | none =>
      cases o with
      | none => simp [omm_none, hr] at h
      | some n =>
        cases hm : meaning l K n <;> simp [omm_some, hm, hr] at h
    | some ks' =>
      have ih := present_mapM' l K rest ks' hr
      cases o with
      | none =>
        simp [omm_none, hr] at h
        subst h
        simp only [Spec.presentNodes]
        exact ih
      | some n =>
        cases hm : meaning l K n with
        | none => simp [omm_some, hm, hr] at h
        | some v =>
          simp [omm_some, hm, hr] at h
          subst h
          show List.mapM (meaning l K) (n :: List.filterMap id rest) = _
          rw [List.mapM_cons, hm, ih]
          rfl

theorem present_mapM (l : View) (K : Nat) (ids : List (Option tree.NodeId)) (ks : List (Option Spec.Node))
    (h : ids.mapM (fun o => o.mapM (meaning l K)) = some ks) :
    (ids.filterMap id).mapM (meaning l K) = some (Spec.presentNodes ks) :=
  present_mapM' l K ids ks h

theorem mapping_means (l : View) (id : tree.NodeId) (kl : tree.NodeList) (vl : tree.NodeList)
    (rest : Option text.TextRange) (range : text.TextRange) (ks vs : List tree.NodeId)
    (kn vn : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hsk : slice l.lists kl.start.val kl.len.val = some ks)
    (hsv : slice l.lists vl.start.val vl.len.val = some vs)
    (hmk : ks.mapM (meaning l k) = some kn) (hmv : vs.mapM (meaning l k) = some vn) :
    Means (l.push ⟨.Pattern (.MatchMapping kl vl rest), range⟩) id
      (.matchMapping kn vn (rest.map specSpan) (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Pattern (.MatchMapping kl vl rest), range⟩
  have hmk' : ks.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchMapping kl vl rest), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some kn := listMapM_le (fun a => meaning_le hsub k a) ks kn hmk
  have hmv' : vs.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchMapping kl vl rest), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vn := listMapM_le (fun a => meaning_le hsub k a) vs vn hmv
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsk, hsv, Option.bind_some, hmk', hmv']
  rfl

theorem mapping_node_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (pos e : Usize) (items : alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)
    (rest : Option text.TextRange) (hg : Good toks s1) (hle : pos.val < e.val)
    (hlt : e.val ≤ toks.val.length) (kn : List (Option Spec.Node)) (vn : List Spec.Node)
    (hmk : MeansOAll (viewOf s1) items.1.val kn) (hmv : MeansAll (viewOf s1) items.2.val vn) :
    pattern.mapping_node s1 pos e items rest ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchMapping (Spec.presentNodes kn) vn (rest.map specSpan)
          (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
            (toks.val[e.val - 1]'(by scalar_tac)).range.«end»⟩))) ⦄ := by
  obtain ⟨keys, values⟩ := items
  unfold pattern.mapping_node
  simp only []
  step with present_nodes_eq (alloc.vec.Vec.deref keys) as ⟨keyv, hkv⟩
  have hkv' : keyv.val = keys.val.filterMap id := by simpa [alloc.vec.Vec.deref] using hkv
  step with add_list_content toks s1 (alloc.vec.Vec.deref keyv) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e' rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
    step with add_list_content toks s2 (alloc.vec.Vec.deref values) g1 hr as ⟨r3, s3, h1, h2, h3, h4, h5⟩
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        obtain ⟨he, hbig⟩ := h4 e' rfl
        subst he
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, by rw [h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val3 =>
      simp only [unbranch] at hcf3
      subst hcf3
      simp only []
      obtain ⟨e3, st3, ln3⟩ := h5 val3 rfl
      step with finish_range toks s3 (.Pattern (.MatchMapping val2 val3 rest)) pos e h1 hr hle hlt
        as ⟨r4, s4, f1, f2, f3, f4⟩
      have hgrow : (viewOf s1).Sub (viewOf s3) := (g2.trans h2).2
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
      · exact ⟨f1, (g2.trans h2).trans f2, by rw [f3, h3, g3], Or.inl ⟨rfl, hlen⟩⟩
      · refine ⟨f1, (g2.trans h2).trans f2, by rw [f3, h3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
        · rw [viewOf_nodes hv]
          simp [hid]
        · rw [hv]
          obtain ⟨K1, hK1⟩ := hmk.grow hgrow
          obtain ⟨K2, hK2⟩ := hmv.grow hgrow
          have hK1' := present_mapM (viewOf s3) (max K1 K2) _ _ (hK1 _ (Nat.le_max_left _ _))
          refine mapping_means (viewOf s3) id val2 val3 rest _ (alloc.vec.Vec.deref keyv).val values.val _ vn
            (max K1 K2) (by simpa [viewOf, treeView] using hid) ?_ ?_ ?_ (hK2 _ (Nat.le_max_right _ _))
          · rw [e3, e2]
            simp only [st2, ln2, vec_deref_length]
            have := slice_append (viewOf s1).lists (alloc.vec.Vec.deref keyv).val
            exact slice_le (List.prefix_append _ _) _ _ _ (by simpa [e2, st2, ln2] using this)
          · rw [e3, e2]
            simp only [st3, ln3, vec_deref_length]
            have := slice_append ((viewOf s1).lists ++ (alloc.vec.Vec.deref keyv).val) values.val
            simpa [e2, e3, st3, ln3, ← List.append_assoc, alloc.vec.Vec.deref] using this
          · rw [show (alloc.vec.Vec.deref keyv).val = keyv.val by simp [alloc.vec.Vec.deref], hkv']
            simpa [alloc.vec.Vec.deref] using hK1'

end seedbed_python.parser
