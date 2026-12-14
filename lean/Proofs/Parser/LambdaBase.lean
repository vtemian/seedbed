import Proofs.Parser.OptList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def NdpSeqOk (toks : alloc.vec.Vec token.Token) (q : lambda.PairSequence) : Prop :=
  q.«end».val ≤ toks.val.length ∧ q.items.val.length ≤ q.«end».val + 1

def HitSz {T : Type} (sz : T → Nat) (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    sz hit.value + pos.val ≤ hit.«end».val
  | .Ok none => True
  | .Err _ => True

def vecSz (v : alloc.vec.Vec tree.NodeId) : Nat := v.val.length

def slashSz (v : SlashWithDefault) : Nat :=
  v.plain_names.val.length + v.names_with_defaults.val.length

def starSz (v : StarEtc) : Nat := v.kwonlyargs.val.length

def zeroSz (_ : NameDefaultPair) : Nat := 0

theorem HitSz.hitEnd {T : Type} {sz : T → Nat} {toks : alloc.vec.Vec token.Token} {pos : Usize}
    {r : core.result.Result (Option (Hit T)) error.ParseError} (h : HitSz sz toks pos r) :
    HitEnd toks pos r := by
  rcases r with (_ | o) | e
  · trivial
  · exact ⟨h.1, h.2.1⟩
  · trivial

@[step]
theorem follows_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (follow : lambda.Follow) (hg : Good toks s) :
    lambda.follows s pos follow ⦃ b => b = true → pos.val < toks.val.length ⦄ := by
  unfold lambda.follows
  cases follow <;> step*

@[step]
theorem follow_width_spec (follow : lambda.Follow) :
    lambda.Follow.width follow ⦃ w => w.val ≤ 1 ⦄ := by
  cases follow <;> simp [lambda.Follow.width]

@[step]
theorem parse_lambda_param_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.parse_lambda_param action.add_arg
  auto_total


@[step]
theorem param_then_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (follow : lambda.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.param_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.param_then
  auto_total

@[step]
theorem parse_lambda_param_no_default_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param_no_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.parse_lambda_param_no_default
  auto_total

@[step]
theorem parse_lambda_kwds_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_kwds src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold lambda.parse_lambda_kwds
  auto_total

@[step]
theorem optional_kwds_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.optional_kwds src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄ := by
  unfold lambda.optional_kwds
  auto_total

@[step]
theorem repeat_param_no_default_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hr : Room toks)
    (hq : SeqOk toks q) :
    lambda.repeat_param_no_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_no_default_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_param_no_default_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hr : Room toks)
    (hq : SeqOk toks q) :
    lambda.repeat_param_no_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold lambda.repeat_param_no_default
  exact repeat_param_no_default_loop_total toks b src s q hg hr hq


def slashOptSz : Option SlashWithDefault → Nat
  | none => 0
  | some v => slashSz v

def starOptSz : Option StarEtc → Nat
  | none => 0
  | some v => starSz v

def partsSz (p : action.ArgumentParts) : Nat :=
  p.slash_without_default.val.length + slashOptSz p.slash_with_default + p.plain_names.val.length +
    p.names_with_default.val.length + starOptSz p.star_etc

macro "close_sz" : tactic => `(tactic| first
  | (simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; done)
  | (simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; scalar_tac)
  | (simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac)
  | (intro v hv; simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; done)
  | (intro v hv; simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; scalar_tac)
  | (intro v hv; simp_all [unbranch, SeqOk, NdpSeqOk, HitOk, HitEnd, HitSz, vecSz, slashSz, starSz, zeroSz, slashOptSz, starOptSz, partsSz, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac))

open Lean Meta Elab Tactic in
elab "split_pairs" : tactic => withMainContext do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      let t ← instantiateMVars d.type
      if t.isAppOf ``Prod then
        liftMetaTactic fun g => do
          return (← g.cases d.fvarId).toList.map (·.mvarId)
        return
  throwError "no pair"

syntax "auto_sz" : tactic
macro_rules
  | `(tactic| auto_sz) => `(tactic| (step*; all_goals first
    | (refine ⟨by assumption, by grow_chain, ?_⟩; close_sz)
    | close_post | close_side | close_sz
    | (split_pairs; auto_sz)
    | (split <;> auto_sz)))

@[step]
theorem slash_no_default_then_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (follow : lambda.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.slash_no_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz vecSz toks pos r ⦄ := by
  unfold lambda.slash_no_default_then
  auto_sz

@[step]
theorem parse_lambda_slash_no_default_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_slash_no_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitSz vecSz toks pos r ⦄ := by
  unfold lambda.parse_lambda_slash_no_default
  auto_sz

end seedbed_python.parser
