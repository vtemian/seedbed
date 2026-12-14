import Proofs.Parser.Helpers
import Proofs.Parser.StringFill
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem is_letter_total (b : U8) : string.is_letter b ⦃ _ => True ⦄ := by
  unfold string.is_letter
  step*

theorem prefix_end_loop_spec (source : Slice U8) (e index : Usize) :
    string.prefix_end_loop source e index ⦃ r => index.val ≤ r.val ∧
      (index.val < r.val → r.val ≤ source.length) ⦄ := by
  unfold string.prefix_end_loop
  dsimp only
  split
  · split
    · step*
    · simp
  · simp
termination_by e.val - index.val
decreasing_by scalar_decr_tac

@[step]
theorem prefix_end_spec (source : Slice U8) (range : text.TextRange) :
    string.prefix_end source range ⦃ r => range.start.val ≤ r.val ∧
      (range.start.val < r.val → r.val ≤ source.length) ⦄ := by
  unfold string.prefix_end
  exact prefix_end_loop_spec source range.«end» range.start

theorem prefix_has_loop_spec (source : Slice U8) (lower upper : U8) (e index : Usize)
    (h : index.val < e.val → e.val ≤ source.length) :
    string.prefix_has_loop source lower upper e index ⦃ _ => True ⦄ := by
  unfold string.prefix_has_loop
  split
  · step*
  · simp
termination_by e.val - index.val
decreasing_by scalar_decr_tac

@[step]
theorem prefix_has_spec (source : Slice U8) (range : text.TextRange) (lower upper : U8) :
    string.prefix_has source range lower upper ⦃ _ => True ⦄ := by
  unfold string.prefix_has
  step as ⟨e, h1, h2⟩
  exact prefix_has_loop_spec source lower upper e range.start h2

@[step]
theorem string_kind_spec (source : Slice U8) (range : text.TextRange) :
    string.string_kind source range ⦃ _ => True ⦄ := by
  unfold string.string_kind
  step*

@[step]
theorem continuation_width_spec (source : Slice U8) (index e : Usize) (h : index.val < e.val)
    (he : e.val ≤ source.length) :
    string.continuation_width source index e ⦃ r => r.val ≤ 3 ∧ r.val ≤ e.val - index.val ⦄ := by
  unfold string.continuation_width
  step*

theorem half_pow (k : Nat) : 2 ^ k / 2 = 0 ∨ ∃ j, j ≤ k ∧ 2 ^ k / 2 = 2 ^ j := by
  cases k with
  | zero => left; decide
  | succ j => right; exact ⟨j, Nat.le_succ j, by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]⟩

theorem half_exact (k : Nat) : 2 ^ k = 1 ∨ 2 ^ k = 2 * (2 ^ k / 2) := by
  cases k with
  | zero => left; rfl
  | succ j => right; rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]

theorem halve_inv (rest step q rest1 : Nat) (hr : rest < 2 * step ∨ (step = 0 ∧ rest = 0))
    (hs : 1 ≤ step) (hq : step = 2 * q ∨ (step = 1 ∧ q = 0))
    (hrest : (step ≤ rest ∧ rest1 = rest - step) ∨ (rest < step ∧ rest1 = rest)) :
    rest1 < 2 * q ∨ (q = 0 ∧ rest1 = 0) := by
  rcases hq with h1 | h1 <;> rcases hr with h2 | h2 <;> rcases hrest with h3 | h3 <;> scalar_tac

theorem widen_loop_spec (h32 : U32.max < Usize.max) (rest step : U32) (weight total : Usize) (V : Nat)
    (hw : weight.val = step.val) (hk : step.val = 0 ∨ ∃ k, k ≤ 31 ∧ step.val = 2 ^ k)
    (hr : rest.val < 2 * step.val ∨ (step.val = 0 ∧ rest.val = 0))
    (hv : total.val + rest.val = V) (hV : V ≤ U32.max) :
    action.widen_loop rest step weight total ⦃ r => r.val = V ⦄ := by
  unfold action.widen_loop
  split
  · rename_i hpos
    obtain ⟨k, hk31, hk2⟩ : ∃ k, k ≤ 31 ∧ step.val = 2 ^ k := by
      rcases hk with h | h
      · scalar_tac
      · exact h
    have hs : 1 ≤ step.val := by scalar_tac
    have hq : step.val = 2 * (step.val / 2) ∨ (step.val = 1 ∧ step.val / 2 = 0) := by
      rcases (by rw [hk2]; exact half_exact k : step.val = 1 ∨ step.val = 2 * (step.val / 2)) with h | h
      · exact Or.inr ⟨h, by rw [h]⟩
      · exact Or.inl h
    have hh2 : step.val / 2 = 0 ∨ ∃ j, j ≤ 31 ∧ step.val / 2 = 2 ^ j := by
      rw [hk2]
      rcases half_pow k with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.le_trans hj hk31, h⟩
    split
    · step*
      · rw [step1_post]; apply halve_inv _ _ _ _ hr hs hq
        exact Or.inl ⟨by assumption, by assumption⟩
    · step*
      · rw [step1_post]; apply halve_inv _ _ _ _ hr hs hq
        exact Or.inr ⟨by scalar_tac, rfl⟩
  · rename_i hz
    simp only [WP.spec_ok]
    scalar_tac
termination_by step.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem widen_spec (h32 : U32.max < Usize.max) (value : U32) :
    action.widen value ⦃ r => r.val = value.val ⦄ := by
  unfold action.widen
  exact widen_loop_spec h32 value 2147483648#u32 2147483648#usize 0#usize value.val rfl
    (Or.inr ⟨31, by decide, by decide⟩) (Or.inl (by scalar_tac)) (by simp) (by scalar_tac)

theorem usize_wide (h32 : U32.max < Usize.max) : 2 * U32.max + 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h] at h32; exact absurd h32 (Nat.lt_irrefl _)
  · rw [h, U32.max_eq, U64.max_eq]; decide

theorem cons_take_drop {α : Type} (l : List α) (i c : Nat) (hi : i < l.length) (hc : 0 < c) :
    [l[i]] ++ (l.drop (i + 1)).take (c - 1) = (l.drop i).take c := by
  rw [List.drop_eq_getElem_cons hi]
  cases c with
  | zero => exact absurd hc (Nat.lt_irrefl 0)
  | succ c' => simp only [List.singleton_append, List.take_succ_cons, Nat.add_sub_cancel]

theorem list_items_loop_spec (h32 : U32.max < Usize.max) (s : Parser) (start count : Usize)
    (items : alloc.vec.Vec tree.NodeId) (offset : Usize)
    (hs : start.val ≤ U32.max) (hc : count.val ≤ U32.max) (ho : offset.val ≤ count.val)
    (hi : items.val.length ≤ offset.val) :
    action.list_items_loop s start count items offset ⦃ r =>
      r.val = items.val ++ ((s.arena.lists.val.drop (start.val + offset.val)).take
        (count.val - offset.val)) ⦄ := by
  have hw := usize_wide h32
  unfold action.list_items_loop
  split
  · step*
    all_goals try scalar_tac
    · have hil : i.val < s.arena.lists.val.length := by scalar_tac
      have e := cons_take_drop s.arena.lists.val i.val (count.val - offset.val) hil (by scalar_tac)
      have e2 : count.val - offset1.val = count.val - offset.val - 1 := by scalar_tac
      have e3 : start.val + offset1.val = i.val + 1 := by scalar_tac
      rw [r_post, items1_post, List.append_assoc, e2, e3, ni_post]
      rw [e, i_post]
    · have hil : s.arena.lists.val.length ≤ (start.val + offset.val) := by scalar_tac
      rw [List.drop_eq_nil_of_le hil]
      simp
  · have h0 : count.val - offset.val = 0 := by scalar_tac
    rw [h0]
    simp
termination_by count.val - offset.val
decreasing_by scalar_decr_tac

@[step]
theorem list_items_spec (h32 : U32.max < Usize.max) (s : Parser) (l : tree.NodeList) :
    action.list_items s l ⦃ r =>
      r.val = (s.arena.lists.val.drop l.start.val).take l.len.val ⦄ := by
  unfold action.list_items
  step with widen_spec h32 as ⟨start, hs⟩
  step with widen_spec h32 as ⟨count, hc⟩
  step with list_items_loop_spec h32 s start count (alloc.vec.Vec.new tree.NodeId) 0#usize
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by simp) as ⟨r, hr⟩
  simp only [hr, hs, hc]
  simp

def ShapeIs (v : View) (id : tree.NodeId) : action.Shape → Prop
  | .Constant lit uni => ∃ lit0 r, v.nodes[id.val]? = some ⟨.Expr (.Constant lit0 uni), r⟩ ∧
      lit.range = r ∧ lit.kind = lit0.kind
  | .Joined l => ∃ r, v.nodes[id.val]? = some ⟨.Expr (.JoinedStr l), r⟩
  | .Other => (∀ lit uni r, v.nodes[id.val]? ≠ some ⟨.Expr (.Constant lit uni), r⟩) ∧
      (∀ l r, v.nodes[id.val]? ≠ some ⟨.Expr (.JoinedStr l), r⟩)

@[step]
theorem shape_of_spec (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) :
    action.shape_of s id ⦃ sh => ShapeIs (viewOf s) id sh ⦄ := by
  unfold action.shape_of
  step with widen_spec h32 as ⟨index, hi⟩
  split
  · rename_i hge
    simp only [WP.spec_ok]
    have hnone : (viewOf s).nodes[id.val]? = none := by
      apply List.getElem?_eq_none
      show s.arena.nodes.val.length ≤ id.val
      scalar_tac
    simp [ShapeIs, hnone]
  · rename_i hlt
    step as ⟨n, hn⟩
    have hv : (viewOf s).nodes[id.val]? = some n := by
      show s.arena.nodes.val[id.val]? = some n
      rw [List.getElem?_eq_getElem (by scalar_tac)]
      simp only [hn, ← hi]
    rcases n with ⟨kind, range⟩
    cases kind <;> rename_i k <;> cases k
    all_goals simp [ShapeIs, hv]

syntax "auto_str" : tactic
syntax "auto_loop" : tactic
syntax "auto_gr" : tactic
macro_rules
  | `(tactic| auto_str) => `(tactic| (step*; all_goals first | (simp; done) | scalar_tac | (simp_all [unbranch, alloc.vec.Vec.deref, Slice.len_val, alloc.vec.Vec.len_val]; scalar_tac) | ((try dsimp only); (split <;> auto_str))))
  | `(tactic| auto_gr) => `(tactic| (step*; all_goals first | (simp_all [unbranch]; done) | (simp_all [unbranch]; exact Grow.refl _) | (simp_all [unbranch]; refine ⟨Grow.refl _, ?_⟩; scalar_tac) | (simp_all [unbranch]; refine ⟨by assumption, by grow_chain, ?_⟩; scalar_tac) | (simp_all [unbranch]; scalar_tac) | scalar_tac | ((try dsimp only); (split <;> auto_gr))))
  | `(tactic| auto_loop) => `(tactic| (step*; all_goals first | (simp; done) | scalar_tac | (simp_all [unbranch, alloc.vec.Vec.deref, Slice.len_val, alloc.vec.Vec.len_val]; scalar_tac) | ((try dsimp only); (split <;> auto_loop)) | skip))

theorem text_is_empty_loop_spec (source : Slice U8) (e index : Usize) (he : e.val ≤ source.length) :
    string.text_is_empty_loop source e index ⦃ _ => True ⦄ := by
  unfold string.text_is_empty_loop
  split
  · step*
  · simp
termination_by e.val - index.val
decreasing_by scalar_decr_tac

@[step]
theorem text_is_empty_spec (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.text_is_empty source range raw ⦃ _ => True ⦄ := by
  unfold string.text_is_empty
  step*
  exact text_is_empty_loop_spec source range.«end» range.start (by scalar_tac)

@[step]
theorem content_range_spec (source : Slice U8) (range : text.TextRange) :
    string.content_range source range ⦃ _ => True ⦄ := by
  unfold string.content_range
  auto_str

@[step]
theorem plain_is_empty_spec (source : Slice U8) (range : text.TextRange) :
    string.plain_is_empty source range ⦃ _ => True ⦄ := by
  unfold string.plain_is_empty
  step*

@[step]
theorem tokenkind_eq_spec (a b : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a b ⦃ _ => True ⦄ := by
  simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq]

@[step]
theorem is_string_start_spec (k : token.TokenKind) : string.is_string_start k ⦃ _ => True ⦄ := by
  unfold string.is_string_start
  step*

@[step]
theorem is_string_end_spec (k : token.TokenKind) : string.is_string_end k ⦃ _ => True ⦄ := by
  unfold string.is_string_end
  step*

@[step]
theorem unicode_marker_spec (source : Slice U8) (range : text.TextRange) :
    string.unicode_marker source range ⦃ _ => True ⦄ := by
  unfold string.unicode_marker
  step*

@[step]
theorem first_byte_spec (source : Slice U8) (start : Usize) :
    string.first_byte source start ⦃ _ => True ⦄ := by
  unfold string.first_byte
  step*

@[step]
theorem after_spec (source : Slice U8) (index : Usize) :
    string.after source index ⦃ _ => True ⦄ := by
  unfold string.after
  step*

@[step]
theorem escape_end_spec (source : Slice U8) (index e : Usize) (raw named : Bool)
    (hi : index.val < e.val) (he : e.val ≤ source.length) :
    string.escape_end source index e raw named ⦃ r => index.val < r.1.val ∧ r.1.val ≤ e.val ⦄ := by
  unfold string.escape_end
  step*

@[step]
theorem is_brace_spec (b : U8) : string.is_brace b ⦃ _ => True ⦄ := by
  unfold string.is_brace
  split <;> simp

@[step]
theorem pair_step_spec (source : Slice U8) (e : Usize) (raw : Bool) (scan : string.PairScan)
    (hi : scan.index.val < e.val) (he : e.val ≤ source.length) :
    string.pair_step source e raw scan ⦃ r => scan.index.val < r.index.val ∧ r.index.val ≤ e.val ⦄ := by
  unfold string.pair_step
  auto_str

theorem last_pair_end_loop_spec (source : Slice U8) (e : Usize) (raw : Bool) (scan : string.PairScan) :
    string.last_pair_end_loop source e raw scan ⦃ _ => True ⦄ := by
  unfold string.last_pair_end_loop
  split
  · dsimp only
    split
    · step as ⟨scan1, h1, h2⟩
      exact last_pair_end_loop_spec source e raw scan1
    · simp
  · simp
termination_by e.val - scan.index.val
decreasing_by scalar_decr_tac

@[step]
theorem last_pair_end_spec (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.last_pair_end source range raw ⦃ _ => True ⦄ := by
  unfold string.last_pair_end
  exact last_pair_end_loop_spec source range.«end» raw ⟨range.start, false, range.start⟩

@[step]
theorem trimmed_range_spec (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.trimmed_range source range raw ⦃ _ => True ⦄ := by
  unfold string.trimmed_range
  step*

@[step]
theorem trimmed_literal_spec (source : Slice U8) (literal : tree.Literal) (raw : Bool) :
    string.trimmed_literal source literal raw ⦃ _ => True ⦄ := by
  unfold string.trimmed_literal
  step*

theorem enclosing_raw_loop_spec (source : Slice U8) (s : Parser) (index depth : Usize)
    (hd : depth.val + index.val ≤ Usize.max) :
    string.enclosing_raw_loop source s index depth ⦃ _ => True ⦄ := by
  unfold string.enclosing_raw_loop
  auto_str
termination_by index.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem enclosing_raw_spec (source : Slice U8) (s : Parser) (pos : Usize) :
    string.enclosing_raw source s pos ⦃ _ => True ⦄ := by
  unfold string.enclosing_raw
  exact enclosing_raw_loop_spec source s pos 0#usize (by scalar_tac)


theorem grow_nodes_length {s s' : Parser} (h : Grow s s') :
    s.arena.nodes.val.length ≤ s'.arena.nodes.val.length := by
  have h1 := h.2.1
  exact h1.length_le

theorem u32_rmax_eq : U32.rMax = U32.max := by
  rw [U32.max_def]; simp [U32.rMax, U32.numBits]

theorem room_for_overflow (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (filler : tree.NodeId) (length extra : Usize) (hg : Good toks s)
    (hbig : U32.max < length.val + extra.val) :
    (do
      let (r, state1) ← string.fill_lists s filler length
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r1, state2) ← string.fill_lists state1 filler extra
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Err error.ParseError.TooLarge, state2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame error.ParseError) residual
          ok (r2, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)) ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      (∀ e, r = .Err e → (viewOf s').Big) ∧ (r = .Ok () → False) ⦄ := by
  step with fill_lists_spec h32 toks s filler length hg as ⟨r, s1, h1, h2, h3, h4⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue u =>
    have hr : r = .Ok () := by simp [hcf, unbranch]
    have h4' := h4 hr
    step with fill_lists_spec h32 toks s1 filler extra h1 as ⟨r2, s2, k1, k2, k3, k4⟩
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Continue u2 =>
      have hr2 : r2 = .Ok () := by simp [hcf2, unbranch]
      have k4' := k4 hr2
      simp only [WP.spec_ok, WP.uncurry']
      refine ⟨k1, Grow.trans h2 k2, fun _ _ => Or.inr (Or.inl ?_), fun h => (by cases h)⟩
      show U32.max < s2.arena.lists.val.length
      scalar_tac
    | Break res =>
      cases res with
      | Ok x => exact nomatch x
      | Err e0 =>
      have e1 : r2 = .Err e0 := by simpa [unbranch] using hcf2
      step as ⟨r3, hr3⟩
      simp only [resErr] at hr3
      simp only [hr3]
      exact ⟨k1, Grow.trans h2 k2, fun e he => k3 e (by rw [e1]; exact he), fun h => (by cases h)⟩
  | Break res =>
    cases res with
    | Ok x => exact nomatch x
    | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3]
    exact ⟨h1, h2, fun e he => h3 e (by rw [e1]; exact he), fun h => (by cases h)⟩

theorem room_for_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (filler : tree.NodeId) (length extra : Usize) (hg : Good toks s)
    (hl : length.val ≤ U32.max) :
    string.room_for s filler length extra ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      (∀ e, r = .Err e → (viewOf s').Big) ∧
      (r = .Ok () → length.val + extra.val ≤ U32.max) ⦄ := by
  unfold string.room_for
  step as ⟨cap, hcap⟩
  have hU := u32_rmax_eq
  split
  · step as ⟨i, hi⟩
    split
    · simp only [WP.spec_ok, WP.uncurry']
      exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun _ => by scalar_tac⟩
    · have := room_for_overflow h32 toks s filler length extra hg (by scalar_tac)
      refine WP.spec_mono this ?_
      rintro ⟨r, s'⟩ h
      simp only [WP.uncurry'] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, fun h' => (h.2.2.2 h').elim⟩
  · have := room_for_overflow h32 toks s filler length extra hg (by scalar_tac)
    refine WP.spec_mono this ?_
    rintro ⟨r, s'⟩ h
    simp only [WP.uncurry'] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, fun h' => (h.2.2.2 h').elim⟩

@[step]
theorem node_start_spec (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) :
    action.node_start s id ⦃ _ => True ⦄ := by
  unfold action.node_start
  step*

@[step]
theorem node_item_spec (h32 : U32.max < Usize.max) (s : Parser) (n : tree.NodeId) :
    string.node_item s n ⦃ _ => True ⦄ := by
  unfold string.node_item
  step*

theorem run_end_loop_loop_spec (items : Slice string.Item) (e : Usize) (he : e.val ≤ items.length) :
    string.run_end_loop_loop items e ⦃ r => e.val ≤ r.val ∧ r.val ≤ items.length ⦄ := by
  unfold string.run_end_loop_loop
  auto_loop
termination_by items.length - e.val
decreasing_by (have h := Slice.len_val items; scalar_decr_tac)

theorem run_end_loop_spec (items : Slice string.Item) (e : Usize) (he : e.val ≤ items.length) :
    string.run_end_loop items e ⦃ r => e.val ≤ r.val ∧ r.val ≤ items.length ⦄ := by
  unfold string.run_end_loop
  exact run_end_loop_loop_spec items e he

@[step]
theorem run_end_spec (items : Slice string.Item) (f : Usize) (hf : f.val < items.length) :
    string.run_end items f ⦃ r => f.val < r.val ∧ r.val ≤ items.length ⦄ := by
  unfold string.run_end
  step as ⟨e, he⟩
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]
    scalar_tac
  · step with run_end_loop_spec items e (by scalar_tac) as ⟨r, hr1, hr2⟩
    scalar_tac

theorem all_empty_loop_spec (items : Slice string.Item) (t index : Usize) (ht : t.val ≤ items.length) :
    string.all_empty_loop items t index ⦃ _ => True ⦄ := by
  unfold string.all_empty_loop
  auto_str
termination_by t.val - index.val
decreasing_by scalar_decr_tac

@[step]
theorem all_empty_spec (items : Slice string.Item) (f t : Usize) (ht : t.val ≤ items.length) :
    string.all_empty items f t ⦃ _ => True ⦄ := by
  unfold string.all_empty
  exact all_empty_loop_spec items t f ht

theorem any_joined_loop_spec (h32 : U32.max < Usize.max) (s : Parser) (parts : Slice tree.NodeId)
    (index : Usize) :
    string.any_joined_loop s parts index ⦃ _ => True ⦄ := by
  unfold string.any_joined_loop
  auto_loop
termination_by parts.length - index.val
decreasing_by all_goals (have h := Slice.len_val parts; scalar_decr_tac)

@[step]
theorem any_joined_spec (h32 : U32.max < Usize.max) (s : Parser) (parts : Slice tree.NodeId) :
    string.any_joined s parts ⦃ _ => True ⦄ := by
  unfold string.any_joined
  exact any_joined_loop_spec h32 s parts 0#usize

@[step]
theorem first_constant_spec (h32 : U32.max < Usize.max) (s : Parser) (parts : Slice tree.NodeId) :
    string.first_constant s parts ⦃ _ => True ⦄ := by
  unfold string.first_constant
  auto_str

theorem nodes_items_loop_spec (h32 : U32.max < Usize.max) (s : Parser) (nodes : Slice tree.NodeId)
    (items : alloc.vec.Vec string.Item) (index : Usize)
    (h : items.val.length + (nodes.length - index.val) ≤ Usize.max) :
    string.nodes_items_loop s nodes items index ⦃ r =>
      r.val.length = items.val.length + (nodes.length - index.val) ⦄ := by
  unfold string.nodes_items_loop
  dsimp only
  split
  · step as ⟨ni, hni⟩
    step as ⟨it⟩
    step as ⟨v, hv⟩
    step as ⟨i1, hi1⟩
    step with nodes_items_loop_spec h32 s nodes v i1 (by simp only [hv, List.length_append, List.length_singleton]; have := Slice.len_val nodes; scalar_tac) as ⟨r, hr⟩
    simp only [hv, List.length_append, List.length_singleton] at hr
    have := Slice.len_val nodes
    scalar_tac
  · simp only [WP.spec_ok]
    have := Slice.len_val nodes
    scalar_tac
termination_by nodes.length - index.val
decreasing_by (have h := Slice.len_val nodes; scalar_decr_tac)

@[step]
theorem nodes_items_spec (h32 : U32.max < Usize.max) (s : Parser) (items : alloc.vec.Vec string.Item)
    (nodes : Slice tree.NodeId) (h : items.val.length + nodes.length ≤ Usize.max) :
    string.nodes_items s items nodes ⦃ r => r.val.length = items.val.length + nodes.length ⦄ := by
  unfold string.nodes_items
  have := nodes_items_loop_spec h32 s nodes items 0#usize (by scalar_tac)
  refine WP.spec_mono this ?_
  intro r hr
  simpa using hr

abbrev PostB {α : Type} (toks : alloc.vec.Vec token.Token) (s : Parser) (P : α → Prop)
    (r : core.result.Result α error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ (∀ e, r = .Err e → (viewOf s').Big) ∧ ∀ v, r = .Ok v → P v

theorem room_break {α β : Type} (toks : alloc.vec.Vec token.Token) (s s1 : Parser) (P : α → Prop)
    (r : core.result.Result β error.ParseError) (h1 : Good toks s1) (h2 : Grow s s1)
    (h3 : ∀ e, r = .Err e → (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          α (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => PostB toks s P r1 s' ⦄ := by
  cases res with
  | Ok x => exact nomatch x
  | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3, PostB]
    exact ⟨h1, h2, fun e he => h3 e (by rw [e1]; cases he; rfl), fun v hv => (by cases hv)⟩

theorem part_items_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (items : alloc.vec.Vec string.Item) (part : tree.NodeId)
    (hg : Good toks s) (hi : items.val.length ≤ U32.max) :
    string.part_items source s items part ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.part_items
  step as ⟨sh, hsh⟩
  split
  · step with room_for_spec h32 toks s part (alloc.vec.Vec.len items) 1#usize hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr
      step as ⟨e⟩
      step as ⟨v, hv⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun w hw => ?_⟩
      cases hw
      simp only [hv, List.length_append, List.length_singleton]
      simp at h4'
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · step as ⟨nodes, hn⟩
    have hnl : nodes.val.length ≤ U32.max := by
      rw [hn]
      simp only [List.length_take]
      scalar_tac
    step with room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes) hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr
      simp at h4'
      step with nodes_items_spec h32 s1 items (alloc.vec.Vec.deref nodes) (by simp [alloc.vec.Vec.deref]; scalar_tac) as ⟨v, hv⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun w hw => ?_⟩
      cases hw
      simp [alloc.vec.Vec.deref] at hv
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · step with room_for_spec h32 toks s part (alloc.vec.Vec.len items) 1#usize hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr
      step as ⟨it⟩
      step as ⟨v, hv⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun w hw => ?_⟩
      cases hw
      simp only [hv, List.length_append, List.length_singleton]
      simp at h4'
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf

theorem flatten_parts_loop_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (parts : Slice tree.NodeId)
    (items : alloc.vec.Vec string.Item) (index : Usize) (hg : Good toks s)
    (hi : items.val.length ≤ U32.max) :
    string.flatten_parts_loop source s parts items index ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.flatten_parts_loop
  dsimp only
  split
  · step as ⟨ni, hni⟩
    step with part_items_spec h32 toks source s items ni hg hi as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue val =>
      have hr : r = .Ok val := by simp [hcf, unbranch]
      have h4' := h4 val hr
      step as ⟨i1, hi1⟩
      step with flatten_parts_loop_spec h32 toks source s1 parts val i1 h1 h4' as ⟨r2, s2, k1, k2, k3, k4⟩
      exact ⟨k1, Grow.trans h2 k2, k3, k4⟩
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · simp only [WP.spec_ok, WP.uncurry', PostB]
    exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun v hv => (by cases hv; exact hi)⟩
termination_by parts.length - index.val
decreasing_by (have h := Slice.len_val parts; scalar_decr_tac)

@[step]
theorem flatten_parts_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (parts : Slice tree.NodeId) (hg : Good toks s) :
    string.flatten_parts source s parts ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.flatten_parts
  exact flatten_parts_loop_spec h32 toks source s parts _ 0#usize hg (by simp)

@[step]
theorem add_with_range_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (range : text.TextRange) (hg : Good toks s) (hr : Room toks) :
    action.add_with_range s kind range ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold action.add_with_range
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', h⟩
  exact push_post toks s _ hg r t' h

@[step]
theorem add_literal_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (lit : tree.Literal)
    (uni : Option tree.Literal) (hg : Good toks s) (hr : Room toks) :
    action.add_literal s lit uni ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold action.add_literal
  step*

@[step]
theorem conversion_code_spec (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (field : string.Field) :
    string.conversion_code source s field ⦃ _ => True ⦄ := by
  unfold string.conversion_code
  auto_str

@[step]
theorem debug_end_spec (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser) (close : Usize)
    (field : string.Field) (hc : close.val < s.tokens.val.length) :
    string.debug_end source s close field ⦃ _ => True ⦄ := by
  unfold string.debug_end
  auto_str

theorem fold_run_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice string.Item)
    (f t : Usize) (values : alloc.vec.Vec tree.NodeId) (hg : Good toks s) (hr : Room toks)
    (hf : f.val < t.val) (ht : t.val ≤ items.length) (hv : values.val.length ≤ f.val) :
    string.fold_run s items f t values ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → v.val.length ≤ t.val ⦄ := by
  unfold string.fold_run
  auto_gr

theorem fold_items_loop_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice string.Item)
    (values : alloc.vec.Vec tree.NodeId) (index : Usize) (hg : Good toks s) (hr : Room toks)
    (hv : values.val.length ≤ index.val) :
    string.fold_items_loop s items values index ⦃ _ s' => Good toks s' ∧ Grow s s' ⦄ := by
  unfold string.fold_items_loop
  dsimp only
  split
  · step as ⟨e, he1, he2⟩
    step with fold_run_spec toks s items index e values hg hr (by scalar_tac) (by scalar_tac)
      (by scalar_tac) as ⟨r, s1, g1, g2, g3⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue v =>
      have hv' : r = .Ok v := by simp [hcf, unbranch]
      have := g3 v hv'
      step with fold_items_loop_spec toks s1 items v e g1 hr (by scalar_tac) as ⟨r2, s2, h1, h2⟩
      exact ⟨h1, Grow.trans g2 h2⟩
    | Break res =>
      step*
  · simp only [WP.spec_ok]
    exact ⟨hg, Grow.refl _⟩
termination_by items.length - index.val
decreasing_by (have h := Slice.len_val items; scalar_decr_tac)

end seedbed_python.parser
