import Proofs.Parser.WhileRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem while_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .while_stmt seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x) :
    AltSpecS st toks src seeds pos whileBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n whileAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .while_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold whileBody
  step with branch_step st toks src seeds he x f hf pos .KwWhile
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
    (SeedsFit.later hfit (by scalar_tac)) (fun e he' => SeedsFit.later hfit he') hN hB s hg hp hml hm hms
    as ⟨r1, s1, a1, a2, a3, a4, a5⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨a1, a2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact a5 [.opt (.ref .else_block)]
      | TooDeep o => exact a5 [.opt (.ref .else_block)]
      | TooLarge => exact a5
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨a1, a2, trivial, trivial, a4, a5 [.opt (.ref .else_block)]⟩
    | some head =>
      simp only []
      obtain ⟨tv, e1, bs, hk0, hsa, hkC, hsb, hmt, hmb⟩ := a5
      obtain ⟨h31, h32, h33⟩ := a3
      have hlt := notEof_lt he h33
      step with hE seeds s1 head.«end» he (SeedsFit.later hfit (by scalar_tac)) a1 hlt
        (by rw [a2.1]; exact hml) a4.1 a4.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨b1, a2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact ev_branch_ok st _ _ .KwWhile pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
              (ev_optref_error st _ _ .else_block _ _ _ (ev_run b6))
          | TooDeep o =>
            exact sq_branch_ok_none st _ _ .KwWhile pos.val e1 tv bs [.opt (.ref .else_block)] _ _ hk0 hsa hkC hsb
              (optref_none_at st _ _ .else_block _ _ _ _
                (run_none_of_parseRule (parseRule_none_le st _ _ hf b6)))
          | TooLarge => exact b6
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | none =>
          simp only []
          step with finish_while_spec toks hr s2 head.value
            (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) pos head.«end» tv bs [] b1 h32
            (hmt.grow b2.2) (hmb.grow b2.2) (MeansAll.nil _) as ⟨r3, s3, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
          · exact ⟨f1, a2.trans (b2.trans f2), trivial, trivial, trivial, hbig⟩
          · refine ⟨f1, a2.trans (b2.trans f2), ⟨by scalar_tac, h32, hid⟩, h33,
              ⟨by rw [f3]; exact MemoCorrect.grow b5 f2.2, by rw [f3]; exact b7⟩,
              .seq [.tok pos.val, .val (.node tv), .tok e1, .val (.nodes bs), .opt none], ?_,
              _, (while_actions st _ pos.val head.«end».val _ _ tv bs []).1, hmean⟩
            exact ev_branch_ok st _ _ .KwWhile pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
              (ev_optref_fail st _ _ .else_block _ _ _ (ev_run b6) (eventually_const (fun n => rfl)))
        | some hit =>
          simp only []
          obtain ⟨os, hsE, hmE⟩ := b6
          obtain ⟨c1, c2, c3, c4⟩ := b3
          step with finish_while_spec toks hr s2 head.value (alloc.vec.Vec.deref hit.value) pos hit.«end»
            tv bs os b1 c2 (hmt.grow b2.2) (hmb.grow b2.2) (by simpa [alloc.vec.Vec.deref] using hmE) as ⟨r3, s3, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
          · exact ⟨f1, a2.trans (b2.trans f2), trivial, trivial, trivial, hbig⟩
          · refine ⟨f1, a2.trans (b2.trans f2), ⟨by scalar_tac, c2, hid⟩, b4,
              ⟨by rw [f3]; exact MemoCorrect.grow b5 f2.2, by rw [f3]; exact b7⟩,
              .seq [.tok pos.val, .val (.node tv), .tok e1, .val (.nodes bs),
                .opt (some (.val (.nodes os)))], ?_,
              _, (while_actions st _ pos.val hit.«end».val _ _ tv bs os).2, hmean⟩
            exact ev_branch_ok st _ _ .KwWhile pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
              (lift_optref_hit_ev st _ _ .else_block _ _ _ _ _ (ev_run hsE) (eventually_const (fun n => rfl)))

theorem while_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x) :
    RawSpecS st toks src .while_stmt whileBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .while_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specS st toks src seeds pos x _ _ _ 0 _
      (while_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hN hB hE))
  rw [chain_run st _ _ .while_stmt pos.val [] whileAlt (while_not_leftRec st)
    (while_body st) n]
  rfl

theorem parse_while_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c)
    (hE : ∀ c, c.val + 1 = b.val → ListSpec st toks src .else_block compound.parse_else_block c) :
    StmtSpec st toks src .while_stmt compound.parse_while_stmt b := by
  rw [parse_while_stmt_eq]
  exact desc_stmt_step st toks src .while_stmt whileBody b
    (fun c hc => while_raw_step st toks src hr c (hN c hc) (hB c hc) (hE c hc))

end seedbed_python.parser
