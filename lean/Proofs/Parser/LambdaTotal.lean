import Proofs.Parser.TotalBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem repeat_param_with_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : lambda.PairSequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : NdpSeqOk toks q) :
    lambda.repeat_param_with_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_with_default_loop
  auto_sz
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_param_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : lambda.PairSequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : NdpSeqOk toks q) :
    lambda.repeat_param_with_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_with_default
  auto_sz

@[step]
theorem repeat_param_maybe_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : lambda.PairSequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : NdpSeqOk toks q) :
    lambda.repeat_param_maybe_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_maybe_default_loop
  auto_sz
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_param_maybe_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : lambda.PairSequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : NdpSeqOk toks q) :
    lambda.repeat_param_maybe_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_maybe_default
  auto_sz

@[step]
theorem param_default_then_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.param_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ := by
  unfold lambda.param_default_then
  auto_sz

@[step]
theorem param_maybe_default_then_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.param_maybe_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ := by
  unfold lambda.param_maybe_default_then
  auto_sz

@[step]
theorem optional_star_etc_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.optional_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧ starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄ := by
  unfold lambda.optional_star_etc
  auto_sz

@[step]
theorem parameters_tail_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.parameters_tail src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧ v.names_with_default.val.length + starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄ := by
  unfold lambda.parameters_tail
  auto_sz

@[step]
theorem slash_with_default_then_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.slash_with_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄ := by
  unfold lambda.slash_with_default_then
  auto_sz

@[step]
theorem star_with_name_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    lambda.star_with_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄ := by
  unfold lambda.star_with_name
  auto_sz

@[step]
theorem star_without_name_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    lambda.star_without_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄ := by
  unfold lambda.star_without_name
  auto_sz

@[step]
theorem slash_no_default_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.slash_no_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.slash_no_default_parameters
  auto_sz

@[step]
theorem slash_with_default_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.slash_with_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.slash_with_default_parameters
  auto_sz

@[step]
theorem plain_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.plain_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.plain_parameters
  auto_sz

@[step]
theorem defaulted_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.defaulted_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.defaulted_parameters
  auto_sz

@[step]
theorem star_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    lambda.star_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.star_parameters
  auto_sz

theorem parse_lambdef_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_lambdef src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_lambdef
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_lambda_params_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.parse_lambda_params
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_lambda_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.parse_lambda_parameters
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_lambda_slash_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_slash_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄ := by
  unfold lambda.parse_lambda_slash_with_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_sz
  | Err e => auto_sz

theorem parse_lambda_star_etc_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄ := by
  unfold lambda.parse_lambda_star_etc
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_sz
  | Err e => auto_sz

theorem parse_lambda_param_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ := by
  unfold lambda.parse_lambda_param_with_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_sz
  | Err e => auto_sz

theorem parse_lambda_param_maybe_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param_maybe_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ := by
  unfold lambda.parse_lambda_param_maybe_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_sz
  | Err e => auto_sz

theorem parse_default_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

end seedbed_python.parser
