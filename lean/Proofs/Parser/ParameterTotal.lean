import Proofs.Parser.Total
import Proofs.Parser.LambdaArgs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def PdpSeqOk (toks : alloc.vec.Vec token.Token) (q : parameter.PairSequence) : Prop :=
  q.«end».val ≤ toks.val.length ∧ q.items.val.length ≤ q.«end».val + 1

macro "close_szp" : tactic => `(tactic| first
  | (simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; done)
  | (simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; scalar_tac)
  | (simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac)
  | (intro v hv; simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; done)
  | (intro v hv; simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; scalar_tac)
  | (intro v hv; simp_all [unbranch, SeqOk, PdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac))

syntax "auto_szp" : tactic
macro_rules
  | `(tactic| auto_szp) => `(tactic| (step*; all_goals first
    | (refine ⟨by assumption, by grow_chain, ?_⟩; close_szp)
    | close_post | close_side | close_szp
    | (split_pairs; auto_szp)
    | (split <;> auto_szp)))

@[step]
theorem follows_def_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (follow : parameter.Follow) (hg : Good toks s) :
    parameter.follows s pos follow ⦃ b => b = true → pos.val < toks.val.length ⦄ := by
  unfold parameter.follows
  cases follow <;> step*

@[step]
theorem follow_def_width_spec (follow : parameter.Follow) :
    parameter.Follow.width follow ⦃ w => w.val ≤ 1 ⦄ := by
  cases follow <;> simp [parameter.Follow.width]

theorem parse_annotation_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_annotation src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_annotation
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

theorem parse_star_annotation_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_star_annotation src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_star_annotation
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

attribute [step] parse_annotation_total parse_star_annotation_total

theorem parse_param_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_param src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_param action.add_annotated_arg
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_total
  | Err e => auto_total

theorem parse_param_star_annotation_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_param_star_annotation src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_param_star_annotation action.add_annotated_arg
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_total
  | Err e => auto_total

attribute [step] parse_param_total parse_param_star_annotation_total

@[step]
theorem param_then_def_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (follow : parameter.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.param_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.param_then
  auto_total

@[step]
theorem star_param_then_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (follow : parameter.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.star_param_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.star_param_then
  auto_total

theorem parse_param_no_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_param_no_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_param_no_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_total
  | Err e => auto_total

theorem parse_param_no_default_star_annotation_total (toks : alloc.vec.Vec token.Token)
    (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_param_no_default_star_annotation src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_param_no_default_star_annotation
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_total
  | Err e => auto_total

attribute [step] parse_param_no_default_total parse_param_no_default_star_annotation_total

theorem parse_kwds_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.parse_kwds src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_kwds
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_total
  | Err e => auto_total

attribute [step] parse_kwds_total

@[step]
theorem optional_kwds_def_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.optional_kwds src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄ := by
  unfold parameter.optional_kwds
  auto_total

@[step]
theorem param_default_def_then_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (follow : parameter.Follow)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    parameter.param_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz zeroSz toks pos r ⦄ := by
  have hD : AllD toks b := allD toks hr b.val b rfl
  unfold parameter.param_default_then
  auto_szp

@[step]
theorem param_maybe_default_def_then_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (follow : parameter.Follow)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    parameter.param_maybe_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz zeroSz toks pos r ⦄ := by
  have hD : AllD toks b := allD toks hr b.val b rfl
  unfold parameter.param_maybe_default_then
  auto_szp

theorem parse_param_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_param_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz zeroSz toks pos r ⦄ := by
  unfold parameter.parse_param_with_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

theorem parse_param_maybe_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_param_maybe_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz zeroSz toks pos r ⦄ := by
  unfold parameter.parse_param_maybe_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

attribute [step] parse_param_with_default_total parse_param_maybe_default_total

@[step]
theorem repeat_def_param_no_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hr : Room toks)
    (hq : SeqOk toks q) :
    parameter.repeat_param_no_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_no_default_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_def_param_no_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hr : Room toks)
    (hq : SeqOk toks q) :
    parameter.repeat_param_no_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_no_default
  exact repeat_def_param_no_default_loop_total toks b src s q hg hr hq

@[step]
theorem slash_no_default_def_then_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (follow : parameter.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.slash_no_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz vecSz toks pos r ⦄ := by
  unfold parameter.slash_no_default_then
  auto_szp

theorem parse_slash_no_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_slash_no_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz vecSz toks pos r ⦄ := by
  unfold parameter.parse_slash_no_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

attribute [step] parse_slash_no_default_total

@[step]
theorem repeat_def_param_with_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : parameter.PairSequence) (hg : Good toks s) (hr : Room toks)
    (hq : PdpSeqOk toks q) :
    parameter.repeat_param_with_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_with_default_loop
  auto_szp
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_def_param_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : parameter.PairSequence) (hg : Good toks s) (hr : Room toks)
    (hq : PdpSeqOk toks q) :
    parameter.repeat_param_with_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_with_default
  exact repeat_def_param_with_default_loop_total toks b src s q hg hr hq

@[step]
theorem repeat_def_param_maybe_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : parameter.PairSequence) (hg : Good toks s) (hr : Room toks)
    (hq : PdpSeqOk toks q) :
    parameter.repeat_param_maybe_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_maybe_default_loop
  auto_szp
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_def_param_maybe_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : parameter.PairSequence) (hg : Good toks s) (hr : Room toks)
    (hq : PdpSeqOk toks q) :
    parameter.repeat_param_maybe_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold parameter.repeat_param_maybe_default
  exact repeat_def_param_maybe_default_loop_total toks b src s q hg hr hq

@[step]
theorem slash_with_default_def_then_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (follow : parameter.Follow) (hg : Good toks s)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    parameter.slash_with_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz slashSz toks pos r ⦄ := by
  unfold parameter.slash_with_default_then
  auto_szp

theorem parse_slash_with_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_slash_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz slashSz toks pos r ⦄ := by
  unfold parameter.parse_slash_with_default
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

@[step]
theorem parse_vararg_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (annotation : parameter.Annotation) (hg : Good toks s)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    parameter.parse_vararg src s pos b annotation ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_vararg
  cases annotation <;> auto_total

@[step]
theorem star_with_name_def_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (annotation : parameter.Annotation) (hg : Good toks s)
    (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    parameter.star_with_name src s pos b annotation ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz starSz toks pos r ⦄ := by
  unfold parameter.star_with_name
  auto_szp

@[step]
theorem star_without_name_def_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    parameter.star_without_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz starSz toks pos r ⦄ := by
  unfold parameter.star_without_name
  auto_szp

theorem parse_star_etc_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz starSz toks pos r ⦄ := by
  unfold parameter.parse_star_etc
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

attribute [step] parse_slash_with_default_total parse_star_etc_total

@[step]
theorem optional_star_etc_def_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.optional_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧
        starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄ := by
  unfold parameter.optional_star_etc
  auto_szp

@[step]
theorem parameters_def_tail_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parameters_tail src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧
        v.names_with_default.val.length + starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄ := by
  unfold parameter.parameters_tail
  auto_szp

@[step]
theorem finish_def_parameters_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : action.ArgumentParts) (start e : Usize) (hg : Good toks s) (hr : Room toks)
    (hs : partsSz parts + start.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    parameter.finish_parameters s parts start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks start s' r ⦄ := by
  unfold parameter.finish_parameters
  step*
  all_goals first
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [HitOk, unbranch]; scalar_tac)
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [HitOk, unbranch])

@[step]
theorem slash_no_default_def_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.slash_no_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.slash_no_default_parameters
  auto_szp

@[step]
theorem slash_with_default_def_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.slash_with_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.slash_with_default_parameters
  auto_szp

@[step]
theorem plain_def_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.plain_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.plain_parameters
  auto_szp

@[step]
theorem defaulted_def_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.defaulted_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.defaulted_parameters
  auto_szp

@[step]
theorem star_def_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.star_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.star_parameters
  auto_szp

@[step]
theorem shared_end_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (plain : Sequence) (defaulted : parameter.PairSequence)
    (hg : Good toks s) (hr : Room toks) (he : defaulted.«end».val ≤ toks.val.length)
    (hs : plain.items.val.length + defaulted.items.val.length + pos.val ≤ defaulted.«end».val) :
    parameter.shared_end src s pos b (plain, defaulted) ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.shared_end
  auto_szp

@[step]
theorem parameters_full_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parameters_full src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.parameters_full
  auto_szp

@[step]
theorem parameters_body_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parameters_body src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.parameters_body
  auto_szp

theorem parse_parameters_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_parameters
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

attribute [step] parse_parameters_total

theorem parse_params_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold parameter.parse_params
  step as ⟨r, hr0⟩
  cases r with
  | Ok v => auto_szp
  | Err e => auto_szp

attribute [step] parse_params_total

end seedbed_python.parser
