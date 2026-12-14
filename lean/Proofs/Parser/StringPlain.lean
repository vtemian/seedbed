import Proofs.Parser.StringContent
import Proofs.Parser.StringRule
import Proofs.Parser.StringJoined
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem prefix_end_eq (source : Slice U8) (range : text.TextRange) :
    string.prefix_end source range ⦃ r => r.val = Spec.prefixEnd (specSrc source) (specSpan range) ⦄ := by
  unfold string.prefix_end
  refine WP.spec_mono (prefix_end_loop_eq source range.«end» (range.«end».val + 1) range.start
    (by scalar_tac)) ?_
  intro r hr
  simp only [Spec.prefixEnd, specSpan, hr]

def tripleFn (source : Slice U8) (op : Usize) (quote : U8) (room : Usize) : Result Bool :=
  if room ≥ 6#usize
  then
    do
    let i1 ← op + 1#usize
    let i2 ← Slice.index_usize source i1
    if i2 = quote
    then
      do
      let i3 ← op + 2#usize
      let i4 ← Slice.index_usize source i3
      ok (decide (i4 = quote))
    else ok false
  else ok false

theorem triple_eq (source : Slice U8) (op : Usize) (quote : U8) (room : Usize) (stop : Nat)
    (hl : stop ≤ source.val.length) (hop : op.val < stop) (hroom : room.val = stop - op.val) :
    tripleFn source op quote room ⦃ t => t = (decide (stop ≥ op.val + 6) &&
      (specSrc source)[op.val + 1]? == some quote.val && (specSrc source)[op.val + 2]? == some quote.val) ⦄ := by
  unfold tripleFn
  split
  · rename_i h6
    have h6' : room.val ≥ 6 := by scalar_tac
    have hs6 : stop ≥ op.val + 6 := by scalar_tac
    step as ⟨x1, hx1⟩
    step as ⟨b1, hb1⟩
    have e1 : (specSrc source)[op.val + 1]? = some b1.val := by
      have : op.val + 1 < source.val.length := by scalar_tac
      simp [specSrc, this, hb1, hx1]
    split
    · rename_i hq
      step as ⟨x2, hx2⟩
      step as ⟨b2, hb2⟩
      have e2 : (specSrc source)[op.val + 2]? = some b2.val := by
        have : op.val + 2 < source.val.length := by scalar_tac
        simp [specSrc, this, hb2, hx2]
      simp only [e1, e2, hs6, hq, decide_true, Bool.true_and, beq_self_eq_true]
      by_cases hb : b2 = quote
      · simp [hb]
      · have : ¬ (b2.val = quote.val) := fun h => hb (by scalar_tac)
        simp [hb, this]
    · rename_i hq
      have : ¬ (b1.val = quote.val) := fun h => hq (by scalar_tac)
      simp [WP.spec_ok, e1, this]
  · rename_i h6
    have : ¬ (stop ≥ op.val + 6) := by scalar_tac
    simp [WP.spec_ok, this]


theorem content_range_eq (source : Slice U8) (range : text.TextRange) :
    string.content_range source range ⦃ r =>
      specSpan r = Spec.contentRange (specSrc source) (specSpan range) ⦄ := by
  have hlen : (specSrc source).length = source.val.length := by simp [specSrc]
  have hl := Slice.len_val source
  unfold string.content_range
  step with prefix_end_eq source range as ⟨op, hop⟩
  step*
  · rename_i hgt
    have hc : ((specSpan range).stop > (specSrc source).length ||
        decide (Spec.prefixEnd (specSrc source) (specSpan range) ≥ (specSpan range).stop)) = true := by
      simp only [specSpan, hlen]; simp; scalar_tac
    unfold Spec.contentRange
    simp only []
    simp only [hc, ↓reduceIte]
    rfl
  · rename_i h1 h2
    have hc : ((specSpan range).stop > (specSrc source).length ||
        decide (Spec.prefixEnd (specSrc source) (specSpan range) ≥ (specSpan range).stop)) = true := by
      rw [← hop]; simp only [specSpan, hlen]; simp; scalar_tac
    unfold Spec.contentRange
    simp only []
    simp only [hc, ↓reduceIte]
    rfl
  · rename_i h1 h2
    have hc : ¬ ((specSpan range).stop > (specSrc source).length ||
        decide (Spec.prefixEnd (specSrc source) (specSpan range) ≥ (specSpan range).stop)) = true := by
      rw [← hop] at *; simp only [specSpan, hlen]; simp; scalar_tac
    have hq : (specSrc source)[op.val]? = some quote.val := by
      have : op.val < source.val.length := by scalar_tac
      simp [specSrc, this, quote_post]
    unfold Spec.contentRange
    simp only []
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [← hop, hq]
    have hrs : range.end.val ≤ source.val.length := by scalar_tac
    have hop2 : op.val < (specSpan range).stop := by simp only [specSpan]; scalar_tac
    have hlq : op.val < source.val.length := by scalar_tac
    split
    · rename_i hroom
      have hs6 : range.end.val ≥ op.val + 6 := by scalar_tac
      step as ⟨i1', hi1'⟩
      step as ⟨b1, hb1⟩
      have e1 : (specSrc source)[op.val + 1]? = some b1.val := by
        have : op.val + 1 < source.val.length := by scalar_tac
        simp [specSrc, this, hb1, hi1']
      split
      · rename_i hq
        step as ⟨i3', hi3'⟩
        step as ⟨b2, hb2⟩
        have e2 : (specSrc source)[op.val + 2]? = some b2.val := by
          have : op.val + 2 < source.val.length := by scalar_tac
          simp [specSrc, this, hb2, hi3']
        have hqv : b1.val = quote.val := by rw [hq]
        split <;> step* <;> split <;> step* <;> simp_all [specSpan] <;> scalar_tac
      · rename_i hq
        have hqv : ¬ b1.val = quote.val := fun h => hq (by scalar_tac)
        have hF : (decide ((specSpan range).stop ≥ op.val + 6) && (specSrc source)[op.val + 1]? == some quote.val &&
            (specSrc source)[op.val + 2]? == some quote.val) = false := by
          simp [e1, hqv]
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        step*
        split <;> step*
        simp_all [specSpan]
        scalar_tac
    · rename_i hroom
      have hn : ¬ range.end.val ≥ op.val + 6 := by scalar_tac
      have hF : (decide ((specSpan range).stop ≥ op.val + 6) && (specSrc source)[op.val + 1]? == some quote.val &&
          (specSrc source)[op.val + 2]? == some quote.val) = false := by
        simp only [specSpan]; simp; scalar_tac
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      step*
      split <;> step* <;> simp_all [specSpan] <;> scalar_tac

end seedbed_python.parser
