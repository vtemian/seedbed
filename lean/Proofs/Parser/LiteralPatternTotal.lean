import Proofs.Parser.TypeParamTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem complex_token_total (which : pattern.Complex) :
    pattern.complex_token which ⦃ _ => True ⦄ := by
  unfold pattern.complex_token
  cases which <;> step*

@[step]
theorem complex_operator_total (which : pattern.Complex) :
    pattern.complex_operator which ⦃ _ => True ⦄ := by
  unfold pattern.complex_operator
  cases which <;> step*

@[step]
theorem singleton_token_total (which : pattern.Singleton) :
    pattern.singleton_token which ⦃ _ => True ⦄ := by
  unfold pattern.singleton_token
  cases which <;> step*

@[step]
theorem singleton_kind_total (which : pattern.Singleton) :
    pattern.singleton_kind which ⦃ _ => True ⦄ := by
  unfold pattern.singleton_kind
  cases which <;> step*

@[step]
theorem negate_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (operand : Hit tree.NodeId) (hg : Good toks s) (hr : Room toks) (hse : pos.val ≤ operand.«end».val)
    (he : operand.«end».val ≤ toks.val.length) :
    pattern.negate s pos operand ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.negate
  auto_total

@[step]
theorem match_value_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (value : Hit tree.NodeId) (hg : Good toks s) (hr : Room toks) (hse : pos.val ≤ value.«end».val)
    (he : value.«end».val ≤ toks.val.length) :
    pattern.match_value s pos value ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.match_value
  auto_total

@[step]
theorem match_singleton_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (which : pattern.Singleton) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.match_singleton s pos which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.match_singleton
  auto_total

@[step]
theorem constant_singleton_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (which : pattern.Singleton) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.constant_singleton s pos which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.constant_singleton
  auto_total

@[step]
theorem negated_number_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos : Usize) (hg : Good toks s) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    pattern.negated_number src s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.negated_number
  auto_total

@[step]
theorem signed_number_alone_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.signed_number_alone src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.signed_number_alone
  auto_total

@[step]
theorem literal_strings_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.literal_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.literal_strings
  auto_total

@[step]
theorem complex_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (which : pattern.Complex) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    pattern.complex src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.complex
  auto_total

@[step]
theorem followed_by_pattern_stop_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) :
    pattern.followed_by_pattern_stop s pos ⦃ _ => True ⦄ := by
  unfold pattern.followed_by_pattern_stop
  step*

@[step]
theorem attr_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.attr_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.attr_raw
  auto_total

@[step]
theorem closed_pattern_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.closed_pattern_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.closed_pattern_raw
  auto_total

@[step]
theorem subject_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.subject_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.subject_tuple
  auto_total

@[step]
theorem patterns_sequence_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (_hD : AllD toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.patterns_sequence src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.patterns_sequence
  auto_total

@[step]
theorem bracket_sequence_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.bracket_sequence src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.bracket_sequence
  auto_total

@[step]
theorem parenthesized_sequence_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.parenthesized_sequence src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.parenthesized_sequence
  auto_total

@[step]
theorem star_capture_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.star_capture src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.star_capture
  auto_total

@[step]
theorem star_wildcard_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    pattern.star_wildcard src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.star_wildcard
  auto_total

@[step]
theorem star_pattern_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.star_pattern_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.star_pattern_raw
  auto_total

@[step]
theorem repeat_maybe_star_pattern_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    pattern.repeat_maybe_star_pattern_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_maybe_star_pattern_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_maybe_star_pattern_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    pattern.repeat_maybe_star_pattern src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_maybe_star_pattern
  exact repeat_maybe_star_pattern_loop_total toks b src s q hg hD hr hq


@[step]
theorem empty_pairs_spec : pattern.empty_pairs ⦃ _ => True ⦄ := by
  unfold pattern.empty_pairs
  step*

@[step]
theorem no_arguments_spec : pattern.no_arguments ⦃ _ => True ⦄ := by
  unfold pattern.no_arguments
  step*

@[step]
theorem present_nodes_loop_spec (items : Slice (Option tree.NodeId))
    (found : alloc.vec.Vec tree.NodeId) (index : Usize) (hf : found.val.length ≤ index.val) :
    pattern.present_nodes_loop items found index ⦃ _ => True ⦄ := by
  unfold pattern.present_nodes_loop
  dsimp only
  split
  · step as ⟨item, hitem⟩
    cases item with
    | none => step*
    | some node =>
      step*
      simp only [found1_post, List.length_append, List.length_singleton]
      scalar_tac
  · step*
termination_by items.val.length - index.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem keyword_ranges_loop_spec (h32 : U32.max < Usize.max) (s : Parser)
    (keys : Slice (Option tree.NodeId)) (ranges : alloc.vec.Vec text.TextRange) (index : Usize)
    (hf : ranges.val.length ≤ index.val) :
    pattern.keyword_ranges_loop s keys ranges index ⦃ _ => True ⦄ := by
  unfold pattern.keyword_ranges_loop
  dsimp only
  split
  · step as ⟨item, hitem⟩
    cases item with
    | none => step*
    | some key =>
      step*
      simp only [ranges1_post, List.length_append, List.length_singleton]
      scalar_tac
  · step*
termination_by keys.val.length - index.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem present_nodes_spec (items : Slice (Option tree.NodeId)) :
    pattern.present_nodes items ⦃ _ => True ⦄ := by
  unfold pattern.present_nodes
  step*

@[step]
theorem keyword_ranges_spec (h32 : U32.max < Usize.max) (s : Parser)
    (keys : Slice (Option tree.NodeId)) :
    pattern.keyword_ranges s keys ⦃ _ => True ⦄ := by
  unfold pattern.keyword_ranges
  step*

@[step]
theorem push_identifiers_good (toks : alloc.vec.Vec token.Token) (s : Parser)
    (items : Slice text.TextRange) (hg : Good toks s) (hr : Room toks) :
    tree.Tree.push_identifiers s.arena items ⦃ _r t' => Good toks { s with arena := t' } ∧
      Grow s { s with arena := t' } ∧ ({ s with arena := t' } : Parser).memo = s.memo ⦄ :=
  WP.spec_mono (add_identifiers_content toks s items hg hr) (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

@[step]
theorem mapping_node_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (items : alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)
    (rest : Option text.TextRange) (hg : Good toks s) (hr : Room toks)
    (hse : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    pattern.mapping_node s pos e items rest ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  obtain ⟨v, v1⟩ := items
  unfold pattern.mapping_node
  auto_total

@[step]
theorem class_node_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (cls : tree.NodeId) (arguments : pattern.ClassArguments) (hg : Good toks s) (hr : Room toks)
    (hse : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    pattern.class_node s pos e cls arguments ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  obtain ⟨patterns, v, v1⟩ := arguments
  unfold pattern.class_node
  auto_total

@[step]
theorem key_literal_or_attr_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.key_literal_or_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.key_literal_or_attr
  auto_total

@[step]
theorem class_head_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.class_head src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.class_head
  auto_total

@[step]
theorem class_without_arguments_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.class_without_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.class_without_arguments
  auto_total

@[step]
theorem class_positional_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.class_positional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.class_positional
  auto_total

@[step]
theorem class_keywords_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.class_keywords src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.class_keywords
  auto_total

@[step]
theorem class_positional_keywords_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.class_positional_keywords src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.class_positional_keywords
  auto_total

@[step]
theorem mapping_rest_only_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val < toks.val.length) :
    pattern.mapping_rest_only src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.mapping_rest_only
  auto_total

@[step]
theorem mapping_items_rest_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val < toks.val.length) :
    pattern.mapping_items_rest src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.mapping_items_rest
  auto_total

@[step]
theorem mapping_items_only_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val < toks.val.length) :
    pattern.mapping_items_only src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.mapping_items_only
  auto_total

@[step]
theorem parse_pair_item_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (which : pattern.PairItem) (hg : Good toks s) (hD : AllD toks b)
    (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_pair_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold pattern.parse_pair_item
  cases which <;> step*

@[step]
theorem repeat_pair_item_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (which : pattern.PairItem) (q : display.PairSequence)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : PairSeqOk toks q) :
    pattern.repeat_pair_item_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  unfold pattern.repeat_pair_item_loop
  step*
  all_goals first | close_post | close_side | (rcases hit with ⟨⟨o, ni⟩, e⟩; auto_total)
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_pair_item_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (which : pattern.PairItem) (q : display.PairSequence)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : PairSeqOk toks q) :
    pattern.repeat_pair_item src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  unfold pattern.repeat_pair_item
  exact repeat_pair_item_loop_total toks b src s which q hg hD hr hq

@[step]
theorem repeat_positional_pattern_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    pattern.repeat_positional_pattern_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_positional_pattern_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_positional_pattern_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    pattern.repeat_positional_pattern src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_positional_pattern
  exact repeat_positional_pattern_loop_total toks b src s q hg hD hr hq

end seedbed_python.parser
