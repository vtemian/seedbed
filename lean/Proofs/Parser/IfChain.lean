import Proofs.Parser.IfAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem if_chain_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (hR : R = .if_stmt ∨ R = .elif_stmt) (kw : token.TokenKind)
    (hkw : ∀ k', k'.read_discriminant = kw.read_discriminant ↔ k' = kw) (hkc : kw ≠ .EndOfFile)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit R seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hI : StmtSpec st toks src .elif_stmt compound.parse_elif_stmt x) :
    AltSpecS st toks src seeds pos (ifChainFn kw) x
      (fun n => (cx st (specSrc src) (specToks toks) pos.val n (ifAlt0 kw)).bind
        (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n (ifAlt1 kw)).bind
          (chooseNext 1 (some .fail))))) f
      (ActQ st (specSrc src) (specToks toks) R pos.val) := by
  intro s hg hml hm hms
  unfold ifChainFn
  unfold compound.if_chain
  step with branch_step st toks src seeds he x f hf pos kw hkw hkc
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
      | InvalidSyntax o => exact agree_first (a5 [.ref .elif_stmt]) (by simp)
      | TooDeep o => exact agree_first (a5 [.ref .elif_stmt]) (by simp)
      | TooLarge => exact agree_first a5 (by simp)
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨a1, a2, trivial, trivial, a4,
        agree_next (cx_mono st _ _ pos.val _) (a5 [.ref .elif_stmt]) (agree_last (a5 [.opt (.ref .else_block)]))⟩
    | some head =>
      simp only []
      obtain ⟨tv, e1, bs, hk0, hsa, hkC, hsb, hmt, hmb⟩ := a5
      obtain ⟨h31, h32, h33⟩ := a3
      have hlt := notEof_lt he h33
      step with hI seeds s1 head.«end» he (SeedsFit.later hfit (by scalar_tac)) a1 hlt
        (by rw [a2.1]; exact hml) a4.1 a4.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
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
          refine ⟨b1, a2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact agree_first (ev_branch_ok st _ _ kw pos.val e1 tv bs [.ref .elif_stmt] _ hk0 hsa hkC hsb
              (ev_ref_error st _ _ .elif_stmt _ _ _ (ev_run b6))) (by simp)
          | TooDeep o =>
            exact agree_first (sq_branch_ok_none st _ _ kw pos.val e1 tv bs [.ref .elif_stmt] _ _ hk0 hsa hkC hsb
              (ev_ref_none st _ _ .elif_stmt _ _ _ _
                (run_none_of_parseRule (parseRule_none_le st _ _ hf b6)))) (by simp)
          | TooLarge => exact agree_first b6 (by simp)
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | some elif =>
          simp only []
          obtain ⟨ev, hsE, hmE⟩ := b6
          obtain ⟨c1, c2, c3⟩ := b3
          step with singleton_seq_content elif.value as ⟨vv, hvv⟩
          step with finish_if_spec toks hr s2 head.value (alloc.vec.Vec.deref vv) pos elif.«end»
            tv bs [ev] b1 c2 (hmt.grow b2.2) (hmb.grow b2.2)
            (by simpa [alloc.vec.Vec.deref, hvv] using MeansAll.single hmE) as ⟨r3, s3, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
          · exact ⟨f1, a2.trans (b2.trans f2), trivial, trivial, trivial, agree_first hbig (by simp)⟩
          · refine ⟨f1, a2.trans (b2.trans f2), ⟨by scalar_tac, c2, hid⟩, b4,
              ⟨by rw [f3]; exact MemoCorrect.grow b5 f2.2, by rw [f3]; exact b7⟩,
              agree_first ⟨.seq [.tok pos.val, .val (.node tv), .tok e1, .val (.nodes bs), .val (.node ev)],
                ev_branch_ok st _ _ kw pos.val e1 tv bs [.ref .elif_stmt] _ hk0 hsa hkC hsb
                  (ev_ref_ok st _ _ .elif_stmt _ _ _ _ _ (ev_run hsE) (eventually_const (fun n => rfl))),
                _, (if_actions st _ R hR pos.val elif.«end».val _ _ tv ev bs []).1, hmean⟩ (by simp)⟩
        | none =>
          simp only []
          have hfail0 : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n (ifAlt0 kw)) .fail :=
            ev_branch_ok st _ _ kw pos.val e1 tv bs [.ref .elif_stmt] _ hk0 hsa hkC hsb
              (ev_ref_fail st _ _ .elif_stmt _ _ _ (ev_run b6))
          step with hE seeds s2 head.«end» he (SeedsFit.later hfit (by scalar_tac)) b1 hlt
            (by rw [b2.1, a2.1]; exact hml) b5 b7 as ⟨r4, s4, h4⟩
          obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h4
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
              refine ⟨d1, a2.trans (b2.trans d2), trivial, trivial, trivial,
                agree_next (cx_mono st _ _ pos.val _) hfail0 (agree_last ?_)⟩
              cases e with
              | InvalidSyntax o =>
                exact ev_branch_ok st _ _ kw pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
                  (ev_optref_error st _ _ .else_block _ _ _ (ev_run d6))
              | TooDeep o =>
                exact sq_branch_ok_none st _ _ kw pos.val e1 tv bs [.opt (.ref .else_block)] _ _ hk0 hsa hkC hsb
                  (optref_none_at st _ _ .else_block _ _ _ _
                    (run_none_of_parseRule (parseRule_none_le st _ _ hf d6)))
              | TooLarge => exact d6
          | Continue val2 =>
            simp only [unbranch] at hcf2
            subst hcf2
            cases val2 with
            | none =>
              simp only []
              step with finish_if_spec toks hr s4 head.value
                (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) pos head.«end» tv bs [] d1 h32
                (hmt.grow (b2.2.trans d2.2)) (hmb.grow (b2.2.trans d2.2)) (MeansAll.nil _)
                as ⟨r3, s3, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
              · exact ⟨f1, a2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial,
                  agree_next (cx_mono st _ _ pos.val _) hfail0 (agree_last hbig)⟩
              · refine ⟨f1, a2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, h32, hid⟩, h33,
                  ⟨by rw [f3]; exact MemoCorrect.grow d5 f2.2, by rw [f3]; exact d7⟩,
                  agree_next (cx_mono st _ _ pos.val _) hfail0 (agree_last
                    ⟨.seq [.tok pos.val, .val (.node tv), .tok e1, .val (.nodes bs), .opt none],
                      ev_branch_ok st _ _ kw pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
                        (ev_optref_fail st _ _ .else_block _ _ _ (ev_run d6)
                          (eventually_const (fun n => rfl))),
                      _, (if_actions st _ R hR pos.val head.«end».val _ _ tv tv bs []).2.1, hmean⟩)⟩
            | some hit =>
              simp only []
              obtain ⟨os, hsE, hmE⟩ := d6
              obtain ⟨c1, c2, c3, c4⟩ := d3
              step with finish_if_spec toks hr s4 head.value (alloc.vec.Vec.deref hit.value) pos hit.«end»
                tv bs os d1 c2 (hmt.grow (b2.2.trans d2.2)) (hmb.grow (b2.2.trans d2.2))
                (by simpa [alloc.vec.Vec.deref] using hmE) as ⟨r3, s3, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
              · exact ⟨f1, a2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial,
                  agree_next (cx_mono st _ _ pos.val _) hfail0 (agree_last hbig)⟩
              · refine ⟨f1, a2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, c2, hid⟩, d4,
                  ⟨by rw [f3]; exact MemoCorrect.grow d5 f2.2, by rw [f3]; exact d7⟩,
                  agree_next (cx_mono st _ _ pos.val _) hfail0 (agree_last
                    ⟨.seq [.tok pos.val, .val (.node tv), .tok e1, .val (.nodes bs),
                        .opt (some (.val (.nodes os)))],
                      ev_branch_ok st _ _ kw pos.val e1 tv bs [.opt (.ref .else_block)] _ hk0 hsa hkC hsb
                        (lift_optref_hit_ev st _ _ .else_block _ _ _ _ _ (ev_run hsE)
                          (eventually_const (fun n => rfl))),
                      _, (if_actions st _ R hR pos.val hit.«end».val _ _ tv tv bs os).2.2, hmean⟩)⟩

end seedbed_python.parser
