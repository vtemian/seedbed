import Proofs.Parser.AttrBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem seeded_name_or_attr_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) :
    SeededSpec st toks src .Attr .name_or_attr pattern.parse_name_or_attr x := by
  intro seeds bs s pos he hlt hg hp hml hm hms
  rw [parse_name_or_attr_eq]
  have ht := hg.1
  by_cases hx : x.val < 2
  · have hxz : x.val / 2 = 0 := by scalar_tac
    by_cases hx0 : x.val = 0
    · refine WP.spec_mono (viaDescend_zero nameOrAttrBody src s pos x hx0) ?_
      rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
      refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
      simp only [Agree, hxz]
      rfl
    · refine viaDescend_pos nameOrAttrBody src s pos x (by scalar_tac) (fun y hy => ?_)
      have hy0 : y.val = 0 := by scalar_tac
      unfold nameOrAttrBody
      refine WP.spec_mono (orElse_zero _ _ src s pos y
        (by rw [parse_attr_eq]; exact parseLR_zero .Attr src s pos y hy0)) ?_
      rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
      refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
      simp only [Agree, hxz]
      rfl
  · have hx2 : 2 ≤ x.val := by scalar_tac
    refine viaDescend_pos nameOrAttrBody src s pos x (by scalar_tac) (fun y hy => ?_)
    have hy1 : 0 < y.val := by scalar_tac
    unfold nameOrAttrBody orElse
    have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
    have hseed := hm.2 pos.val hl .Attr
    simp only [addSeed, and_self, ↓reduceIte] at hseed
    have hfits := hg.2 pos.val hl .Attr
    have hsolid := hms pos.val hl .Attr
    rw [parse_attr_eq]
    rcases seedOk_cases hseed with ⟨hE, rfl⟩ | ⟨lv, node, q, hE, rfl, hmv⟩
    · step with parseLR_seeded .Attr src s pos y hy1 hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
      rw [hE] at h1
      simp only [memoRes] at h1
      subst h1
      subst s1
      step as ⟨cf, hcf⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e => simp [unbranch] at hcf
      | Continue val =>
        simp only [unbranch, core.result.Result.Ok.injEq] at hcf
        subst hcf
        simp only []
        unfold tokElse
        step with at_kind_spec s pos .Name kind_name as ⟨bb, hbb⟩
        split
        · rename_i hb
          obtain ⟨hlt', hkk⟩ := hbb.mp hb
          have hk' := kindAt_of_at toks s pos.val .Name ht hlt' hkk
          step with name_ctx_prod .Load toks hr src s pos hp hg as ⟨r, s1, p1, p2, p3, p4⟩
          rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
          · exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
          · have hme : e.val ≤ toks.val.length := by scalar_tac
            have hkt : (toks.val[pos.val]).kind = .Name := by subst ht; exact hkk
            refine ⟨p1, p2, ⟨by scalar_tac, hme, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [p3]; exact MemoCorrect.grow hm p2.2, by rw [p3]; exact hms⟩,
              .val (.node (.name .Load (Spec.tokSpan (specToks toks) pos.val))), ?_, ?_⟩
            · have hpe : e.val - 1 = pos.val := by scalar_tac
              simp only [hpe, hkt]
              rfl
            · refine ⟨1, fun n hn => ?_⟩
              cases n with
              | zero => exact absurd hn (by decide)
              | succ m => simp only [he]; exact noa_seeded_name st _ _ m pos.val hk'
            · refine ⟨_, rfl, ?_⟩
              rw [tokspan_eq toks pos.val hp]
              exact hmv
        · rename_i hb
          have hk' := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h))
          unfold noMatchFn
          step*
          subst_vars
          exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
            ⟨1, fun n hn => by
              cases n with
              | zero => exact absurd hn (by decide)
              | succ m => exact noa_seeded_none st _ _ m pos.val hk'⟩⟩
    · rw [hE] at hfits
      have hsol := hsolid node q hE
      obtain ⟨hn0, -, hqle⟩ := hfits
      have hpq : pos.val < q.val := hlt _ _ rfl
      step with parseLR_seeded .Attr src s pos y hy1 hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
      rw [hE] at h1
      simp only [memoRes] at h1
      subst h1
      subst s1
      step as ⟨cf, hcf⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e => simp [unbranch] at hcf
      | Continue val =>
        simp only [unbranch, core.result.Result.Ok.injEq] at hcf
        subst hcf
        simp only [WP.spec_ok]
        refine ⟨hg, Grow.refl _, ⟨Nat.le_of_lt hpq, hqle, hn0⟩, hsol, ⟨hm, hms⟩,
          .val (.node lv), ⟨1, fun n hn => ?_⟩, lv, rfl, hmv⟩
        cases n with
        | zero => exact absurd hn (by decide)
        | succ m => exact noa_seeded_ok st _ _ m pos.val q.val lv

end seedbed_python.parser
