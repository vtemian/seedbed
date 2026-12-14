import Proofs.Parser.BranchBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def flavorLen : compound.Flavor → Nat
  | .Plain => 1
  | .Async => 2

@[step]
theorem flavor_at_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (keyword : token.TokenKind) (hg : Good toks s) :
    compound.flavor_at s pos keyword ⦃ r =>
      ∀ f, r = some f → pos.val + flavorLen f ≤ toks.val.length ⦄ := by
  unfold compound.flavor_at
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    step*
    intro f hf
    cases hf
    have := hb hbt
    simp only [flavorLen]
    scalar_tac
  · step as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      step as ⟨i, hi⟩
      step as ⟨b2, hb2⟩
      split
      · rename_i hb2t
        step*
        intro f hf
        cases hf
        have := hb2 hb2t
        simp only [flavorLen]
        scalar_tac
      · step*
    · step*

@[step]
theorem after_keyword_total (toks : alloc.vec.Vec token.Token) (flavor : compound.Flavor)
    (pos : Usize) (hr : Room toks) (h : pos.val + flavorLen flavor ≤ toks.val.length) :
    compound.after_keyword pos flavor ⦃ r => r.val = pos.val + flavorLen flavor ⦄ := by
  unfold compound.after_keyword
  cases flavor
  · step*
    simp only [flavorLen]
    scalar_tac
  · step*
    simp only [flavorLen]
    scalar_tac

@[step]
theorem block_was_tried_total (tried : Option Usize) (e : Usize) :
    compound.block_was_tried tried e ⦃ _ => True ⦄ := by
  unfold compound.block_was_tried
  cases tried <;> simp

@[step]
theorem finish_for_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (parts : compound.ForParts) (orelse : Slice tree.NodeId) (e : Usize) (hg : Good toks s)
    (hr : Room toks) (hse : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    compound.finish_for s pos parts orelse e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.finish_for
  auto_total

@[step]
theorem finish_try_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (parts : compound.TryParts) (tail : compound.TryTail) (hg : Good toks s)
    (hr : Room toks) (hse : pos.val ≤ tail.«end».val) (he : tail.«end».val ≤ toks.val.length) :
    compound.finish_try s pos parts tail ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.finish_try
  auto_total

@[step]
theorem for_header_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.for_header src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.for_header
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem with_items_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.with_items src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.with_items
  have hD : AllD toks b := allD toks hr b.val b rfl
  step*
  all_goals first | close_list | close_side


@[step]
theorem expressions_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.expressions_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.expressions_tuple
  auto_total

@[step]
theorem expressions_single_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.expressions_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.expressions_single
  auto_total

@[step]
theorem parse_expressions_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.parse_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.parse_expressions
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

@[step]
theorem with_plain_head_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.with_plain_head src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.with_plain_head
  step*
  all_goals close_list

@[step]
theorem with_parenthesised_head_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.with_parenthesised_head src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold compound.with_parenthesised_head
  step*
  all_goals first
    | close_list
    | (by_cases hb1 : b1 = true
       · simp only [hb1, ↓reduceIte]
         step*
         all_goals close_list
       · have hb1' : b1 = false := by simpa using hb1
         simp only [hb1', Bool.false_eq_true, ↓reduceIte]
         step*
         all_goals close_list)

end seedbed_python.parser
