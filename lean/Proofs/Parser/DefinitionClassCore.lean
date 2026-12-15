import Proofs.Parser.DefinitionClassRest
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem class_core (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_def_raw seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hA : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (decs : Slice tree.NodeId) (dv : List Spec.Node) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmd : MeansAll (viewOf s) decs.val dv) :
    definition.class_with_decorators src s pos x decs ⦃ r s' =>
      AltPostS st toks src seeds pos (fun n => cx st (specSrc src) (specToks toks) pos.val n classAlt) f
        (ClassQ st (specSrc src) (specToks toks) pos.val dv) s r s' ⦄ := by
  have ht := hg.1
  unfold definition.class_with_decorators
  step with at_kind_spec s pos .KwClass
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hkk⟩ := hb.mp hbt
    have hk0 := kindAt_of_at toks s pos.val .KwClass ht hlt hkk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hb1t
      have hk1 := kindAt_of_at toks s i.val .Name ht hlt1 hkk1
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Name := by rw [← hi]; exact hk1
      have hnext := next_lt_at he ht hlt1 hkk1 (by simp)
      have hti : i.val < toks.val.length := by rw [← ht]; exact hlt1
      step as ⟨t, htv⟩
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos.val + 2 := by scalar_tac
      step with hL seeds s i1 he (SeedsFit.later hfit (by rw [hi1']; scalar_tac)) hg
        (by rw [hi1']; scalar_tac) hml hm hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      rw [hi1'] at g6
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨g1, g2, trivial, trivial, trivial,
            lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
              (olc_err st toks src _ _ _ _ hf _ _ _ _ g6))⟩
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only [bind_ok]
          refine WP.spec_mono (class_rest_spec st toks src seeds hr pos x f hf hfit he hA hB s s1 t i i1
            (alloc.vec.Vec.new tree.NodeId) decs [] dv (.opt none) (by scalar_tac) hti
            (by rw [htv]; simp [ht]) g1 g2 (by rw [g2.1]; exact hml) g5 g7
            (by simpa [alloc.vec.Vec.new] using MeansAll.nil _) (hmd.grow g2.2) rfl) ?_
          rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          rw [hi, hi1'] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6) t6))⟩
        | some hit =>
          simp only [bind_ok]
          obtain ⟨vs, hsa, hmv⟩ := g6
          obtain ⟨h31, h32, h33, h34⟩ := g3
          refine WP.spec_mono (class_rest_spec st toks src seeds hr pos x f hf hfit he hA hB s s1 t i hit.«end»
            hit.value decs vs dv (.opt (some (.val (.nodes vs)))) (by scalar_tac) hti
            (by rw [htv]; simp [ht]) g1 g2 (by rw [g2.1]; exact hml) g5 g7 hmv (hmd.grow g2.2) rfl) ?_
          rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          rw [hi] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa) t6))⟩
    · rename_i hb1t
      have hk1 := kindAt_of_not_at toks s i.val .Name ht (fun h => hb1t (hb1.mpr h))
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Name := by
        rw [← hi]; exact hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp [classAlt, cx_seq, SQ_tok, hk0, hk1'])⟩
  · rename_i hbt
    have hk0 := kindAt_of_not_at toks s pos.val .KwClass ht (fun h => hbt (hb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [classAlt, cx_seq, SQ_tok, hk0])⟩

end seedbed_python.parser
