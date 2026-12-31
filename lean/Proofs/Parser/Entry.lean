import Proofs.Parser.Top
import Proofs.Parser.Step
import Proofs.Tokenize
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def AllUnknown (rows : List LogicalRow) : Prop :=
  ∀ i (h : i < rows.length) rule, memoAt rows[i] rule = .Unknown

@[step]
theorem is_significant_spec (kind : token.TokenKind) : is_significant kind ⦃ _ => True ⦄ := by
  unfold is_significant core.cmp.PartialEq.ne.trait_default
  simp [core.cmp.PartialEq.ne.default, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq]
  repeat' split
  all_goals simp

theorem push_if_spec (b : Bool) (kept : alloc.vec.Vec token.Token) (t : token.Token)
    (h : kept.val.length < Usize.max) :
    (if b = true then alloc.vec.Vec.push kept t else ok kept) ⦃ k =>
      k.val.length ≤ kept.val.length + 1 ⦄ := by
  split
  · step*
    simp_all
  · simp

@[step]
theorem significant_tokens_loop_spec (tokens : Slice token.Token) (kept : alloc.vec.Vec token.Token)
    (index : Usize) (hi : index.val ≤ tokens.length) (hk : kept.val.length ≤ index.val) :
    append_significant_loop tokens kept index ⦃ v => v.val.length ≤ tokens.length ⦄ := by
  unfold append_significant_loop
  dsimp only
  split
  · step as ⟨t, ht⟩
    step as ⟨bb⟩
    step with push_if_spec bb kept t (by scalar_tac) as ⟨kept1, hk1⟩
    step*
  · step*
termination_by tokens.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem significant_tokens_spec (tokens : Slice token.Token) :
    significant_tokens tokens ⦃ v => v.val.length ≤ tokens.length ⦄ := by
  unfold significant_tokens append_significant alloc.vec.Vec.with_capacity
  step*

private theorem memo_row_clone (row : MemoRow) :
    MemoRow.Insts.CoreCloneClone.clone row = ok row := by
  rfl

@[step]
theorem empty_memo_spec (count : Usize) :
    empty_memo count ⦃ v => v.val.length = count.val ∧ AllUnknown v.val ∧
      (count.val ≤ U32.max → v.Valid) ⦄ := by
  unfold empty_memo alloc.vec.Vec.with_capacity
  step with empty_row_spec as ⟨row, hp, hs, hrow⟩
  step with alloc.vec.from_elem_global_spec MemoRow.Insts.CoreCloneClone row count
    (memo_row_clone row) as ⟨v, hv, hl⟩
  step as ⟨capacity, hc⟩
  refine ⟨(memo_length _).trans hl, ?_, ?_⟩
  · intro i hi r
    simp only [MemoTable.val, hv, List.getElem_mapIdx, List.getElem_replicate]
    exact hrow i r
  · intro h
    refine MemoTable.Valid.init _ (hl.trans_le h) ?_ rfl
    intro i hi
    simp only [hv, List.getElem_replicate]
    rw [link_zero_iff, hp]
    decide

@[step]
theorem ends_with_end_of_file_spec (tokens : Slice token.Token) :
    ends_with_end_of_file tokens ⦃ _ => True ⦄ := by
  unfold ends_with_end_of_file
  step*

abbrev emptyTree : tree.Tree :=
  ⟨alloc.vec.Vec.new tree.Node, alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new text.TextRange,
    alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.CmpOperator, 0#u32⟩

theorem start_state (src : Slice U8)
    (tokens : alloc.vec.Vec token.Token) (openers : alloc.vec.Vec Usize) (memo : MemoTable)
    (hop : 0 < openers.val.length → string.string_openers tokens.deref = ok openers)
    (hu : AllUnknown memo.val) (hv : memo.Valid)
    (h32 : U32.max < Usize.max) (hlen : tokens.val.length + 2 ≤ Usize.max)
    (h3 : 3 * tokens.val.length ≤ U32.max) :
    let s : Parser := ⟨tokens, openers, emptyTree, memo, false⟩
    Good tokens s ∧ Room tokens ∧
      MemoCorrect (specSrc src) (specToks tokens) noSeeds (viewOf s) s.memo.val ∧
      MemoSolid tokens s.memo.val := by
  refine ⟨⟨rfl, fun i hi rule => ?_, ⟨hv, hop⟩⟩, ⟨h32, hlen, h3⟩,
    MemoCorrect.unknown _ _ _ _ hu (by rw [specToks_length]; exact h3),
    fun i hi rule node e he => ?_⟩
  · simp only [] at hi ⊢
    rw [hu i hi rule]
    trivial
  · rw [hu i hi rule] at he
    cases he

theorem start_significant_spec (tokens : alloc.vec.Vec token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.val.length + 2 ≤ Usize.max) :
    start_significant tokens ⦃ r => ∀ p, r = .Ok p → Good p.tokens p ∧ Room p.tokens ⦄ := by
  unfold start_significant alloc.vec.Vec.with_capacity
  dsimp only
  split
  · simp
  rename_i hsmall
  simp only [parser.MAX_TOKENS] at hsmall
  step*
  intro p hp
  cases hp
  refine ⟨⟨rfl, fun i hi rule => ?_, ⟨memo_post2 (by scalar_tac), by simp⟩⟩,
    ⟨h32, by scalar_tac, by scalar_tac⟩⟩
  simp only [] at hi ⊢
  rw [memo_post1 i hi rule]
  trivial

theorem start_parser_spec (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    start_parser tokens ⦃ r => ∀ p, r = .Ok p → Good p.tokens p ∧ Room p.tokens ⦄ := by
  unfold start_parser
  step with significant_tokens_spec tokens as ⟨k, hk⟩
  exact start_significant_spec k h32 (by scalar_tac)

theorem refusal_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (hg : Good toks s) (hr : Room toks) :
    refusal src s ⦃ _ => True ⦄ := by
  unfold refusal
  step with parse_statements_total toks MAX_DEPTH src s 0#usize hg hr (by simp) as ⟨r, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    simp only []
    cases v with
    | none =>
      simp only []
      step*
    | some hit =>
      simp only []
      step*
  | Break e => step*

theorem parse_of_tracked (source : Slice U8) (tokens : Slice token.Token)
    (P : core.result.Result tree.Tree error.ParseError → Prop)
    (h : parse_tracked source tokens ⦃ r => match r with
      | .Ok pair => P (.Ok pair.1)
      | .Err e => P (.Err e) ⦄) :
    parse source tokens ⦃ r => P r ⦄ := by
  unfold parse
  step with h as ⟨r, hr⟩
  cases r with
  | Ok pair =>
    obtain ⟨t, scan⟩ := pair
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    change ok (core.result.Result.Ok t) ⦃ r => P r ⦄
    simp only [WP.spec_ok]
    exact hr
  | Err e =>
    step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
    subst hcf
    step with from_residual_spec as ⟨r', hr'⟩
    subst hr'
    exact hr

theorem tracked_of_significant (source : Slice U8) (tokens : Slice token.Token)
    (P : core.result.Result (tree.Tree × Bool) error.ParseError → Prop)
    (h : significant_tokens tokens ⦃ k => parse_significant source k ⦃ r => match r with
      | .Ok pair => P (.Ok (pair.1, pair.2.1))
      | .Err e => P (.Err e) ⦄ ⦄) :
    parse_tracked source tokens ⦃ r => P r ⦄ := by
  unfold parse_tracked
  step with h as ⟨k, hk⟩
  step with hk as ⟨r, hr⟩
  cases r with
  | Ok pair =>
    obtain ⟨t, scan, kept⟩ := pair
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    change ok (core.result.Result.Ok (t, scan)) ⦃ r => P r ⦄
    simp only [WP.spec_ok]
    exact hr
  | Err e =>
    step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
    subst hcf
    step with from_residual_spec as ⟨r', hr'⟩
    subst hr'
    exact hr

theorem parse_significant_returns (source : Slice U8) (tokens : alloc.vec.Vec token.Token)
    (h32 : U32.max < Usize.max) (hlen : tokens.val.length + 2 ≤ Usize.max) :
    parse_significant source tokens ⦃ r => ∀ p, r = .Ok p →
      p.1.root.val < p.1.nodes.val.length ⦄ := by
  unfold parse_significant
  step with start_significant_spec tokens h32 hlen as ⟨r0, h0⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    have hv := h0 v (by simp_all [unbranch])
    obtain ⟨hg, hr⟩ := hv
    step with parse_file_total v.tokens MAX_DEPTH source v 0#usize hg hr (by simp) as ⟨r, s', g1, g2, g3⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Continue val2 =>
      simp only []
      cases val2 with
      | none =>
        simp only []
        step with refusal_spec v.tokens source s' g1 hr as ⟨r2, hr2⟩
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Continue val3 => simp_all [unbranch]
        | Break e2 => step*
      | some hit =>
        simp only [WP.spec_ok]
        intro p hp
        cases hp
        have he : r = .Ok (some hit) := by simpa [unbranch] using hcf1
        rw [he] at g3
        exact g3.2.2
    | Break e1 => step*
  | Break e =>
    step*

theorem parse_returns (source : Slice U8) (tokens : Slice token.Token)
    (h32 : U32.max < Usize.max) (hlen : tokens.length + 2 ≤ Usize.max) :
    parse source tokens ⦃ r => ∀ t, r = .Ok t → t.root.val < t.nodes.val.length ⦄ := by
  refine parse_of_tracked source tokens (fun r => ∀ t, r = .Ok t → t.root.val < t.nodes.val.length) ?_
  apply tracked_of_significant
  refine WP.spec_mono (significant_tokens_spec tokens) ?_
  intro k hk
  refine WP.spec_mono (parse_significant_returns source k h32 (by scalar_tac)) ?_
  intro r h
  cases r with
  | Ok pair =>
    simp only []
    intro t ht
    cases ht
    exact h pair rfl
  | Err _ => simp

theorem tokenize_then_parse (source : Slice U8) (h32 : U32.max < Usize.max)
    (hsize : 2 * source.length + 4 ≤ Usize.max) :
    lexer.tokenize source ⦃ r => match r with
      | .Ok tokens => WellFormed source tokens.val ∧
        parse source (alloc.vec.Vec.deref tokens) ⦃ t =>
          ∀ tree, t = .Ok tree → tree.root.val < tree.nodes.val.length ⦄
      | .Err _ => True ⦄ :=
  WP.spec_mono (lexer.tokenize_count source (by scalar_tac)) (fun r h => by
    cases r with
    | Ok tokens =>
      refine ⟨h.1, parse_returns source _ h32 ?_⟩
      have h2 := h.2
      simp only [Slice.length, vec_deref_length]
      scalar_tac
    | Err _ => trivial)

end seedbed_python.parser
