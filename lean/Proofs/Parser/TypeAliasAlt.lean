import Proofs.Parser.TypeAliasTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ta_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .type_alias seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    AltSpec st toks src seeds pos taBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n typeAliasAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_alias pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold taBody
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  have hw' : w.val.map (fun u => u.val) = Spec.Body.word "type" := by
    rw [hw]
    simp [Array.to_slice, Spec.Body.word]
  rw [hw'] at hb
  split
  · rename_i hbt
    have hsoft := hb.mp hbt
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hb1t
      have hk1 := kindAt_of_at toks s i.val .Name ht hlt1 hkk1
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Name := by
        rw [← hi]; exact hk1
      have hnext := next_lt_at he ht hlt1 hkk1 (by simp)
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
        | Err err =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨g1, g2, trivial, trivial, trivial,
            lift_soft st _ _ _ _ _ _ _ hsoft (lift_tok st _ _ _ _ _ _ _ hk1'
              (olc_err st toks src _ _ _ _ hf _ _ _ _ g6))⟩
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only [bind_ok]
          step with ta_tail_alt st toks src seeds hr s s1 pos i i1 x f hf hfit he hi (by scalar_tac)
            (by scalar_tac) hp hE (alloc.vec.Vec.new tree.NodeId) [] (.opt none)
            (fun q e ev => (type_alias_actions st _ pos.val q pos.val i.val e ev).1) g1 g2
            (by rw [g2.1]; exact hml) g5 g7 (by simp [alloc.vec.Vec.new]; exact MeansAll.nil _)
            as ⟨r2, s2, tp⟩
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tp
          rw [hi, hi1'] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_soft st _ _ _ _ _ _ _ hsoft (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6) t6))⟩
        | some hit =>
          simp only [bind_ok]
          obtain ⟨vs, hsa, hmv⟩ := g6
          obtain ⟨h31, h32, h33, h34⟩ := g3
          step with ta_tail_alt st toks src seeds hr s s1 pos i hit.«end» x f hf hfit he hi
            (by scalar_tac) h32 hp hE hit.value vs (.opt (some (.val (.nodes vs))))
            (fun q e ev => (type_alias_actions st _ pos.val q pos.val i.val e ev).2 vs) g1 g2
            (by rw [g2.1]; exact hml) g5 g7 hmv as ⟨r2, s2, tp⟩
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tp
          rw [hi] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_soft st _ _ _ _ _ _ _ hsoft (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa) t6))⟩
    · rename_i hb1t
      have hk1 := kindAt_of_not_at toks s i.val .Name ht (fun h => hb1t (hb1.mpr h))
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Name := by
        rw [← hi]; exact hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp [typeAliasAlt, cx_seq, SQ_soft, hsoft, SQ_tok, hk1'])⟩
  · rename_i hbt
    have hsoft : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "type") = false := by
      cases h : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "type")
      · rfl
      · exact absurd (hb.mpr h) hbt
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [typeAliasAlt, cx_seq, SQ_soft, hsoft])⟩

theorem ta_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .type_alias taBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .type_alias _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (ta_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hL hE))
  rw [chain_run st _ _ .type_alias pos.val [] typeAliasAlt (type_alias_not_leftRec st)
    (type_alias_body st) n]
  rfl

theorem parse_type_alias_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .type_params type_param.parse_type_params c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .type_alias statement.parse_type_alias b := by
  rw [parse_type_alias_eq]
  exact desc_rule_step st toks src .type_alias taBody b
    (fun c hc => ta_raw_step st toks src hr c (hL c hc) (hE c hc))

end seedbed_python.parser
