import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem solidStop_of_solid (v : List token.Token) (e start : Nat) (he0 : 0 < e) (hle : e ≤ v.length)
    (hs : Spec.isLayoutKind (v[e - 1]'(by scalar_tac)).kind = false) :
    solidStop v e start = (v[e - 1]'(by scalar_tac)).range.«end».val := by
  have hidx : loopIdx v e = e := by
    match e, he0 with
    | 1, _ => rfl
    | m + 2, _ =>
      have hv : v[m + 1]? = some (v[m + 1]'(by scalar_tac)) := List.getElem?_eq_getElem (by scalar_tac)
      simp only [loopIdx, hv]
      simp only [Nat.add_one_sub_one] at hs
      simp [hs]
  have hmin : min e v.length = e := Nat.min_eq_left hle
  have hne : e ≠ 0 := by scalar_tac
  simp only [solidStop, hmin, hidx, hne, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by scalar_tac)]
  rfl

theorem lastSolid_eq (toks : List token.Token) :
    ∀ q, Spec.lastSolid (toks.map specTok) q =
      if loopIdx toks q = 0 then none else (toks.map specTok)[loopIdx toks q - 1]?
  | 0 => rfl
  | 1 => by simp [Spec.lastSolid, loopIdx]
  | m + 2 => by
    have ih := lastSolid_eq toks (m + 1)
    simp only [Spec.lastSolid, loopIdx, List.getElem?_map]
    cases hv : toks[m + 1]? with
    | none => simpa [hv] using ih
    | some t =>
      by_cases hl : Spec.isLayoutKind t.kind = true
      · simpa [hv, hl, specTok] using ih
      · simp at hl
        simp [hv, hl, specTok]

theorem startOf_specToks (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Spec.startOf (specToks toks) p = (toks.val[p]?.map (fun t => t.range.start.val)).getD 0 := by
  simp only [Spec.startOf, specToks, List.getElem?_map]
  cases toks.val[p]? <;> simp [specTok]

theorem extra_eq_solidStop (toks : alloc.vec.Vec token.Token) (p q : Nat) (hq : q ≤ toks.val.length) :
    Spec.extra (specToks toks) p q =
      ⟨(toks.val[p]?.map (fun t => t.range.start.val)).getD 0, solidStop toks.val q p⟩ := by
  have hl := lastSolid_eq toks.val q
  have hmin : min q toks.val.length = q := Nat.min_eq_left hq
  have hle := loopIdx_le toks.val q
  unfold Spec.extra
  simp only [specToks]
  rw [hl]
  simp only [solidStop, hmin]
  by_cases hz : loopIdx toks.val q = 0
  · simp only [hz, ↓reduceIte]
    have := startOf_specToks toks p
    simp only [specToks] at this
    rw [this]
  · simp only [hz, ↓reduceIte]
    have hlt : loopIdx toks.val q - 1 < toks.val.length := by scalar_tac
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    have := startOf_specToks toks p
    simp only [specToks] at this
    simp only [Option.map_some, this, specTok]
    rfl

theorem end_offset_solid (s : Parser) (start e : Usize) (he : e.val ≤ s.tokens.val.length)
    (hsol : start.val < e.val → ∃ h : e.val - 1 < s.tokens.val.length,
      Spec.isLayoutKind (s.tokens.val[e.val - 1]).kind = false) :
    end_offset s start e ⦃ v => v.val = solidStop s.tokens.val e.val start.val ⦄ := by
  unfold end_offset
  split
  · rename_i h1
    dsimp only
    split
    · rename_i h2
      step*
      obtain ⟨hl, hs⟩ := hsol h1
      rw [solidStop_of_solid s.tokens.val e.val start.val (by scalar_tac) he hs]
      simp_all
    · scalar_tac
  · exact last_solid_end_exact s e start

theorem finish_extra (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos e : Usize) (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length)
    (he : e.val ≤ toks.val.length)
    (hsol : pos.val < e.val → ∃ h : e.val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e.val - 1]).kind = false) :
    action.finish s kind pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val = s.arena.nodes.val.length ∧ ∃ range : text.TextRange,
        viewOf s' = (viewOf s).push ⟨kind, range⟩ ∧
        specSpan range = Spec.extra (specToks toks) pos.val e.val) ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; exact hp
  have hel : e.val ≤ s.tokens.val.length := by rw [ht]; exact he
  unfold action.finish action.add_node action.node_range
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_solid s pos e hel (by rw [ht]; exact hsol) as ⟨c, hc⟩
  rw [track_pattern_eq, bind_ok]
  step with tree_push_spec s.arena _ hr.1 as ⟨x, hp'⟩
  obtain ⟨r, t'⟩ := x
  simp only [] at hp'
  have hq := push_post toks s _ hg r t' hp'
  rcases hp' with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · step*
    all_goals first
      | (simp_all [unbranch]; done)
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch, resErr, View.Big, viewOf, treeView])
  · step*
    all_goals first
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch])
      | (refine ⟨hq.1, hq.2.1, Or.inr ⟨id, by simp_all [unbranch], hid, ⟨a, c⟩, ?_, ?_⟩⟩
         · show treeView t' = _
           rw [hv]
           rfl
         · rw [extra_eq_solidStop toks pos.val e.val he]
           have htv : s.tokens.val = toks.val := by rw [ht]
           simp only [htv] at ha hc
           simp only [specSpan, ha, hc]
           simp [List.getElem?_eq_getElem hp])

theorem expr_means (l : View) (id value : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l value v) :
    Means (l.push ⟨.Stmt (.Expr value), range⟩) id (.expr v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Stmt (.Expr value), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k value = some v from
    meaning_le (View.Sub.push l _) k value v hk]
  rfl

end seedbed_python.parser
