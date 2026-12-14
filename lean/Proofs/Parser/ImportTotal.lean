import Proofs.Parser.SimpleTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem node_text_range_spec (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) :
    action.node_text_range s id ⦃ _ => True ⦄ := by
  unfold action.node_text_range
  step*

@[step]
theorem level_of_spec (count : Usize) : import.level_of count ⦃ _ => True ⦄ := by
  unfold import.level_of
  step*

@[step]
theorem skip_dots_loop_total (toks : alloc.vec.Vec token.Token) (s : Parser) (at_pos dots : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : at_pos.val ≤ toks.val.length) :
    import.skip_dots_loop s at_pos dots ⦃ r => ∀ v, r = .Ok v →
      at_pos.val ≤ v.1.val ∧ v.1.val ≤ toks.val.length ⦄ := by
  unfold import.skip_dots_loop
  step*
termination_by toks.val.length - at_pos.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step]
theorem skip_dots_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos count : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    import.skip_dots s pos count ⦃ r => ∀ v, r = .Ok v →
      pos.val ≤ v.1.val ∧ v.1.val ≤ toks.val.length ⦄ := by
  unfold import.skip_dots
  step*

@[step]
theorem alias_after_total (toks : alloc.vec.Vec token.Token) (s : Parser) (nm : text.TextRange)
    (pos after : Usize) (hg : Good toks s) (hr : Room toks) (hpa : pos.val ≤ after.val)
    (hp : after.val ≤ toks.val.length) :
    import.alias_after s nm pos after ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.alias_after
  auto_total

@[step]
theorem dotted_name_node_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (hg : Good toks s) (hr : Room toks) (hpa : pos.val ≤ e.val)
    (hp : e.val ≤ toks.val.length) :
    import.dotted_name_node s pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.dotted_name_node
  auto_total

@[step]
theorem dotted_name_first_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    import.dotted_name_first s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.dotted_name_first
  auto_total

@[step]
theorem targets_star_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    import.targets_star s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ := by
  unfold import.targets_star
  auto_list

@[step]
theorem dotted_name_extend_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    import.dotted_name_extend src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.dotted_name_extend
  auto_total

@[step]
theorem dotted_name_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    import.dotted_name_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.dotted_name_raw
  auto_total

@[step]
theorem targets_parenthesised_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    import.targets_parenthesised src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ := by
  unfold import.targets_parenthesised
  auto_list

@[step]
theorem targets_plain_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    import.targets_plain src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ := by
  unfold import.targets_plain
  auto_list

@[step]
theorem import_from_module_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    import.import_from_module src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.import_from_module
  step*
  all_goals first
    | close_post
    | (rcases val with ⟨ad, cnt⟩; auto_total)

@[step]
theorem import_from_dots_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    import.import_from_dots src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold import.import_from_dots
  step*
  all_goals first
    | close_post
    | (rcases val with ⟨ad, cnt⟩; auto_total)

end seedbed_python.parser
