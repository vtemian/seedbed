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
theorem parse_mapping_pattern_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    pattern.parse_mapping_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.parse_mapping_pattern
  auto_total

@[step]
theorem parse_class_pattern_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    pattern.parse_class_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.parse_class_pattern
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

end seedbed_python.parser
