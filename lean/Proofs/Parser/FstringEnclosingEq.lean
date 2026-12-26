import Proofs.Parser.StringOpeners
import Proofs.Parser.StringRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem enclosing_raw_loop_eq (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser)
    (ht : s.tokens = toks) (f : Nat) (index depth : Usize) (hf : index.val < f)
    (hd : depth.val + index.val ≤ Usize.max) :
    string.enclosing_raw_loop source s index depth ⦃ r =>
      r = Spec.enclosingRawLoop (specSrc source) (specToks toks) f index.val depth.val ⦄ := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
  have hlen : (specToks toks).length = s.tokens.val.length := by rw [ht, specToks_length]
  unfold string.enclosing_raw_loop
  split
  · rename_i hi
    dsimp only
    split
    · rename_i hle
      have hle' : index.val ≤ (specToks toks).length := by rw [hlen]; scalar_tac
      step as ⟨index1, hindex1⟩
      step as ⟨t, ht'⟩
      have hlt : index.val - 1 < toks.val.length := by scalar_tac
      have htt : t = toks.val[index.val - 1] := by
        subst ht
        rw [ht']
        simp [hindex1]
      have htk : (specToks toks)[index.val - 1]? = some (specTok t) := by
        rw [htt]
        simp [specToks, hlt]
      have hpos : index.val > 0 := by scalar_tac
      step with is_string_end_eq t.kind as ⟨b, hb⟩
      split
      · rename_i hbt
        have hk := hb.mp hbt
        step as ⟨depth1, hdepth1⟩
        step with enclosing_raw_loop_eq toks source s ht f' index1 depth1 (by scalar_tac) (by scalar_tac)
          as ⟨r, hr⟩
        rw [hr]
        simp only [Spec.enclosingRawLoop, hpos, hle', htk, specTok, hindex1, hdepth1]
        simp [hk]
      · rename_i hbt
        have hk : ¬ (t.kind = .FstringEnd ∨ t.kind = .TstringEnd) := fun h => hbt (hb.mpr h)
        simp only [not_or] at hk
        step with is_string_start_eq t.kind as ⟨b1, hb1⟩
        split
        · rename_i hb1t
          have hk1 := hb1.mp hb1t
          split
          · rename_i hd0
            step with prefix_has_eq source t.range 114#u8 82#u8 as ⟨r, hr⟩
            rw [hr]
            have hd0' : depth.val = 0 := by scalar_tac
            simp only [Spec.enclosingRawLoop, hpos, hle', htk, specTok, hd0']
            simp [hk.1, hk.2, hk1, specSpan]
          · rename_i hd0
            step as ⟨depth1, hdepth1⟩
            step with enclosing_raw_loop_eq toks source s ht f' index1 depth1 (by scalar_tac) (by scalar_tac)
              as ⟨r, hr⟩
            rw [hr]
            have hd0' : depth.val ≠ 0 := by
              intro h
              exact hd0 (by scalar_tac)
            simp only [Spec.enclosingRawLoop, hpos, hle', htk, specTok, hindex1, hdepth1]
            simp [hk.1, hk.2, hk1, hd0']
        · rename_i hb1t
          have hk1 : ¬ (t.kind = .FstringStart ∨ t.kind = .TstringStart) := fun h => hb1t (hb1.mpr h)
          simp only [not_or] at hk1
          step with enclosing_raw_loop_eq toks source s ht f' index1 depth (by scalar_tac) (by scalar_tac)
            as ⟨r, hr⟩
          rw [hr]
          simp only [Spec.enclosingRawLoop, hpos, hle', htk, specTok, hindex1]
          simp [hk.1, hk.2, hk1.1, hk1.2]
    · rename_i hle
      step*
      have : ¬ index.val ≤ (specToks toks).length := by rw [hlen]; scalar_tac
      simp [Spec.enclosingRawLoop, this]
  · rename_i hi
    step*
    have : ¬ index.val > 0 := by scalar_tac
    simp [Spec.enclosingRawLoop, this]
termination_by index.val
decreasing_by all_goals scalar_decr_tac

theorem enclosing_raw_eq (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser)
    (ht : s.tokens = toks) (pos : Usize) :
    string.enclosing_raw source s pos ⦃ r =>
      r = Spec.enclosingRaw (specSrc source) (specToks toks) pos.val ⦄ := by
  unfold string.enclosing_raw
  exact enclosing_raw_loop_eq toks source s ht (pos.val + 1) pos 0#usize (by scalar_tac) (by scalar_tac)

theorem format_raw_eq (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser)
    (hg : Good toks s) (pos : Usize) (hp : pos.val < toks.val.length) :
    string.format_raw source s pos ⦃ r =>
      r = Spec.enclosingRaw (specSrc source) (specToks toks) pos.val ⦄ := by
  rw [← hg.1] at hp ⊢
  unfold string.format_raw
  dsimp only
  split
  · step as ⟨top, htop⟩
    have hop := opener_raw_code s.tokens s.openers (hg.2.2.openers (by scalar_tac)) pos.val (by scalar_tac)
    dsimp only at hop
    rw [← htop] at hop
    have hle := hop.1
    rw [hop.2]
    split
    · have hn : top.val ≠ 0 := by scalar_tac
      have hb : top ≤ alloc.vec.Vec.len s.tokens := by scalar_tac
      simp only [hn, hb, ↓reduceIte]
      step as ⟨j, hj⟩
      step as ⟨t, ht⟩
      step with prefix_has_eq source t.range 114#u8 82#u8 as ⟨r, hr⟩
      rw [hr, ← hj, tokSpan_spec s.tokens j.val (by scalar_tac), ht]
    · have hz : top.val = 0 := by scalar_tac
      simp [hz]
  · exact enclosing_raw_eq s.tokens source s rfl pos

end seedbed_python.parser
