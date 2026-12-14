import Proofs.Parser.ForStmtBlock
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forIdx : compound.Flavor → Nat
  | .Plain => 0
  | .Async => 1

def forPre : compound.Flavor → Nat → List (Spec.PTree Spec.Value)
  | .Plain, c => [.tok c]
  | .Async, c => [.tok c, .tok (c + 1)]

def forAcc (fl : compound.Flavor) (c : Nat) (tv iv : Spec.Node) (e1 e2 : Nat) : List (Spec.PTree Spec.Value) :=
  ((forPre fl c ++ [.val (.node tv), .tok e1, .empty]) ++ [.val (.node iv)]) ++ [.tok e2, .opt none]

theorem for_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor)
    (c : Nat) (tv iv : Spec.Node) (e1 e2 : Nat) (bs : List Spec.Node) (p e : Nat) (os : List Spec.Node) :
    (Spec.grammar st).action src toks .for_stmt p e
      (.alt (forIdx fl) (.seq (forAcc fl c tv iv e1 e2 ++ [.val (.nodes bs), .opt none]))) =
      .node (forNode fl tv iv bs [] (Spec.extra toks p e)) ∧
    (Spec.grammar st).action src toks .for_stmt p e
      (.alt (forIdx fl) (.seq (forAcc fl c tv iv e1 e2 ++ [.val (.nodes bs), .opt (some (.val (.nodes os)))]))) =
      .node (forNode fl tv iv bs os (Spec.extra toks p e)) := by
  cases fl <;>
  simp [forAcc, forPre, forIdx, forNode, grammar_action, Spec.Rule.isStub, Spec.Rule.written,
    Spec.spineAction, Spec.forStmtAction, Spec.orelseOf]

def forAfterM (fl : compound.Flavor) (source : Slice U8) (state : Parser) (pos val : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let i ← compound.after_keyword pos fl
  let (r1, state1) ← compound.for_header source state i val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => let r2 ← no_match tree.NodeId
              ok (r2, state1)
    | some header => forBlockM fl source state1 val pos header
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem for_after_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (fl : compound.Flavor) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .for_stmt seeds pos.val) (hd : pos.val + flavorLen fl < toks.val.length)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hX : RuleSpec st toks src .star_expressions expression.parse_star_expressions x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x) :
    ∀ s, Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      forAfterM fl src s pos x ⦃ r s' =>
        AltPostS st toks src seeds pos
          (fun n => SQx st (specSrc src) (specToks toks) (forIdx fl) n (.ref .star_targets :: forTail)
            (forPre fl pos.val) (pos.val + flavorLen fl)) f
          (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_stmt pos.val nodes t hit)
          s r s' ⦄ := by
  intro s hg hml hm hms
  have hl1 : 1 ≤ flavorLen fl := by cases fl <;> simp [flavorLen]
  unfold forAfterM
  step with after_keyword_total toks fl pos hr hd.le as ⟨ip, hip⟩
  step with for_header_spec st toks src seeds (forIdx fl) (forPre fl pos.val) pos.val ip x f hf hfit
    (by scalar_tac) (by scalar_tac) he hS hX s hg hml hm hms as ⟨r1, s1, h1, h2, h3, h4, h5⟩
  rw [hip] at h5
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
      refine ⟨h1, h2, trivial, trivial, trivial, ?_⟩
      cases err with
      | InvalidSyntax o => exact h5
      | TooDeep o => exact h5
      | TooLarge => exact h5
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨h1, h2, trivial, trivial, h4, h5⟩
    | some header =>
      simp only []
      obtain ⟨⟨tgt, iter⟩, hend⟩ := header
      obtain ⟨tv, iv, e1, e2, hsa, hk1, hsb, hk2, hee, hn2, hmt, hmi⟩ := h5
      obtain ⟨hh1, hh2⟩ := h3
      simp only [] at hee hmt hmi hh1 hh2 h4
      step with for_block_spec st toks src seeds hr he fl (forIdx fl)
        (forAcc fl pos.val tv iv e1 e2) tv iv pos x f hf hfit hB hE
        (fun bs => for_actions st _ _ fl pos.val tv iv e1 e2 bs) tgt iter hend (by scalar_tac) (by scalar_tac)
        s1 h1 (by rw [h2.1]; exact hml) (by simpa using h4.1) (by simpa using h4.2) hmt hmi
        as ⟨r2, s2, a⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      refine ⟨a1, h2.trans a2, a3, a4, a5, ?_⟩
      have w0 : Agree (fun n => SQx st (specSrc src) (specToks toks) (forIdx fl) n forTail3
          (forAcc fl pos.val tv iv e1 e2) hend.val) f
          (ActQ st (specSrc src) (specToks toks) .for_stmt pos.val (viewOf s2)) (viewOf s2).Big r2 :=
        agree_last (i := forIdx fl) a6
      rw [hee] at w0
      exact for_wrap st _ _ (forIdx fl) (forPre fl pos.val) (pos.val + flavorLen fl) e1 e2 f tv iv hsa hk1 hsb hk2 w0

end seedbed_python.parser
