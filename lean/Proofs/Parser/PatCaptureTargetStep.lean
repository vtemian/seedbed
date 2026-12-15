import Proofs.Parser.PatCaptureTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem us_word (w : Slice U8) (hw : w = Array.to_slice (Array.make 1#usize [ 95#u8 ])) :
    w.val.map (fun u => u.val) = Spec.Body.word "_" := by
  rw [hw]
  simp [Array.to_slice, Spec.Body.word]

theorem soft_false (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (b : Bool) (hb : b = true ↔ Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "_") = true)
    (hbt : ¬ b = true) :
    Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "_") = false := by
  cases h : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "_")
  · rfl
  · exact absurd (hb.mpr h) hbt

theorem pt_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hr : Room toks) (hp : pos.val < toks.val.length) :
    AltSpec st toks src seeds pos ptBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n ptAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .pattern_capture_target pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold ptBody
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  rw [us_word w hw] at hb
  split
  · rename_i hbt
    have hsoft := hb.mp hbt
    step*
    subst_vars
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [cx_pt, hsoft])⟩
  · rename_i hbt
    have hsoft := soft_false toks src pos b hb hbt
    step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt, hkk⟩ := hb1.mp hb1t
      have hk' := kindAt_of_at toks s pos.val .Name ht hlt hkk
      step as ⟨i, hi⟩
      have hi' : i.val = pos.val + 1 := by scalar_tac
      step with stop_spec toks s i hg as ⟨b2, hb2⟩
      split
      · rename_i hb2t
        have hstop := hb2.mp hb2t
        rw [hi'] at hstop
        step*
        subst_vars
        exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
          eventually_const (fun n => by simp [cx_pt, hsoft, hk', hstop])⟩
      · rename_i hb2t
        have hstop : ¬ StopAt (specToks toks) (pos.val + 1) := by
          rw [← hi']
          exact fun h => hb2t (hb2.mpr h)
        step with pt_tail_spec toks hr s pos i hg hp hi' as ⟨r, s1, p1, p2, p3, p4⟩
        rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
        · exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
        · have hme : e.val ≤ toks.val.length := by scalar_tac
          have hkt : (toks.val[pos.val]).kind = .Name := by subst ht; exact hkk
          have hnl : Spec.isLayoutKind (toks.val[pos.val]).kind = false := by
            rw [hkt]; simp [Spec.isLayoutKind]
          refine ⟨p1, p2, ⟨by scalar_tac, hme, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            ⟨by rw [p3]; exact MemoCorrect.grow hm p2.2, by rw [p3]; exact hms⟩,
            .seq [.empty, .tok pos.val, .empty],
            eventually_const (fun n => by simp [cx_pt, hsoft, hk', hstop, he]), ?_⟩
          · have hpe : e.val - 1 = pos.val := by scalar_tac
            simp only [hpe]
            exact hnl
          · refine ⟨.name .Store (specSpan (toks.val[pos.val]).range), ?_, hmv⟩
            rw [pt_action, tokSpan_spec toks pos.val hp]
    · rename_i hb1t
      have hk' := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb1t (hb1.mpr h))
      step*
      subst_vars
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => by simp [cx_pt, hsoft, hk'])⟩

theorem pt_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) :
    RawSpec st toks src .pattern_capture_target ptBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .pattern_capture_target _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (pt_alt st toks src seeds pos x _ hr hp))
  rw [chain_run st _ _ .pattern_capture_target pos.val [] ptAlt (pt_leftRec st) (pt_body st) n]
  rfl

theorem parse_pattern_capture_target_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target b := by
  rw [parse_pattern_capture_target_eq]
  exact desc_rule_step st toks src .pattern_capture_target ptBody b
    (fun c _ => pt_raw_step st toks src hr c)

end seedbed_python.parser
