import Proofs.Parser.LoopTryHelpers
import Proofs.Parser.ParameterTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem parse_func_type_comment_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    definition.parse_func_type_comment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_func_type_comment
  auto_total

@[step]
theorem function_returns_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    definition.function_returns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.function_returns
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem class_arguments_of_total (arguments : alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId) :
    definition.class_arguments_of arguments ⦃ _ => True ⦄ := by
  obtain ⟨a, c⟩ := arguments
  unfold definition.class_arguments_of
  simp

@[step]
theorem class_arguments_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    definition.class_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold definition.class_arguments
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem finish_function_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : definition.FunctionParts) (decorators : Slice tree.NodeId) (start e empty_at : Usize)
    (hg : Good toks s) (hr : Room toks) (hse : start.val ≤ e.val) (he : e.val ≤ toks.val.length)
    (hem : empty_at.val ≤ toks.val.length) :
    definition.finish_function s parts decorators (start, e) empty_at ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks start s' r ⦄ := by
  unfold definition.finish_function
  auto_total

@[step]
theorem finish_class_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : definition.ClassParts) (decorators : Slice tree.NodeId) (start e : Usize)
    (hg : Good toks s) (hr : Room toks) (hse : start.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    definition.finish_class s parts decorators (start, e) ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks start s' r ⦄ := by
  unfold definition.finish_class
  auto_total

@[step]
theorem function_tail_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (decorators : Slice tree.NodeId)
    (head : definition.FunctionHead) (hg : Good toks s) (hr : Room toks) (hD2 : AllD2 toks b)
    (hse : head.start.val ≤ head.next.val) (hp : head.next.val ≤ toks.val.length)
    (hem : head.empty_at.val ≤ toks.val.length) :
    definition.function_tail src s b decorators head ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks head.start s' r ⦄ := by
  unfold definition.function_tail
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem function_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (decorators : Slice tree.NodeId)
    (head : definition.FunctionHead) (hg : Good toks s) (hr : Room toks) (hD2 : AllD2 toks b)
    (hse : head.start.val ≤ head.next.val) (hp : head.next.val ≤ toks.val.length) :
    definition.function_parameters src s b decorators head ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks head.start s' r ⦄ := by
  unfold definition.function_parameters
  auto_total

@[step]
theorem function_with_decorators_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (decorators : Slice tree.NodeId)
    (hg : Good toks s) (hr : Room toks) (hD2 : AllD2 toks b)
    (_hp : pos.val ≤ toks.val.length) :
    definition.function_with_decorators src s pos b decorators ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold definition.function_with_decorators
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem class_with_decorators_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (decorators : Slice tree.NodeId)
    (hg : Good toks s) (hr : Room toks) (hD2 : AllD2 toks b)
    (_hp : pos.val ≤ toks.val.length) :
    definition.class_with_decorators src s pos b decorators ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold definition.class_with_decorators
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem compound_function_def_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_function_def
  auto_total

@[step]
theorem compound_class_def_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_class_def
  auto_total

theorem parse_function_def_raw_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_function_def_raw
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_class_def_raw_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_class_def_raw
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_function_def_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_function_def
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first
      | close_post
      | (have e1 : val = v := by cases cf <;> simp [unbranch] at cf_post <;> simp_all
         subst e1
         exact hD2)
      | (have e1 : val = v := by cases cf <;> simp [unbranch] at cf_post <;> simp_all
         have e2 : val2.val + 1 = val.val :=
           ‹∀ w : Usize, r2 = .Ok w → w.val + 1 = val.val› val2
             (by rw [‹r2 = unbranch cf2›, ‹cf2 = _›]; rfl)
         have := hr0 v rfl
         exact ih val2 (by scalar_tac))
      | (have h := ‹HitEnd toks pos r1›
         rw [‹r1 = unbranch cf1›, ‹cf1 = _›, ‹val1 = _›] at h
         exact h.2)
      | (have hpe : pos.val ≤ decorators.end.val := by
           have h := ‹HitEnd toks pos r1›
           rw [‹r1 = unbranch cf1›, ‹cf1 = _›, ‹val1 = _›] at h
           exact h.1
         close_post)
  | Err e => auto_total

theorem parse_class_def_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_class_def
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first
      | close_post
      | (have e1 : val = v := by cases cf <;> simp [unbranch] at cf_post <;> simp_all
         subst e1
         exact hD2)
      | (have e1 : val = v := by cases cf <;> simp [unbranch] at cf_post <;> simp_all
         have e2 : val2.val + 1 = val.val :=
           ‹∀ w : Usize, r2 = .Ok w → w.val + 1 = val.val› val2
             (by rw [‹r2 = unbranch cf2›, ‹cf2 = _›]; rfl)
         have := hr0 v rfl
         exact ih val2 (by scalar_tac))
      | (have h := ‹HitEnd toks pos r1›
         rw [‹r1 = unbranch cf1›, ‹cf1 = _›, ‹val1 = _›] at h
         exact h.2)
      | (have hpe : pos.val ≤ decorators.end.val := by
           have h := ‹HitEnd toks pos r1›
           rw [‹r1 = unbranch cf1›, ‹cf1 = _›, ‹val1 = _›] at h
           exact h.1
         close_post)
  | Err e => auto_total

end seedbed_python.parser
