import Proofs.Parser.WithStmtPlainStage
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def QWt (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor) (nodes : View)
    (t : Spec.PTree Spec.Value) (hit : Hit compound.WithClauses) : Prop :=
  ∃ is bs, MeansAll nodes hit.value.items.val is ∧ MeansAll nodes hit.value.body.val bs ∧
    ∀ p e, (Spec.grammar st).action src toks .with_stmt p e t =
      .node (wnode fl is bs (Spec.extra toks p e))

def Fw (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor) (c q : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (FaF st src toks fl c q n).bind (chooseNext (parIdx fl)
    ((FbF st src toks fl c q n).bind (chooseNext (parIdx fl + 1) (some .fail))))

theorem sq_mono (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (items : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) : Mono (fun n => SQ st src toks n items acc p) :=
  fun n m h => Spec.execSeq_le src toks (fun q r' => Spec.run_le src toks (Spec.grammar st) n m h _ q r') _
    items false acc p

theorem with_clauses_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (fl : compound.Flavor)
    (c : Nat) (q : Usize) (hcq : c < q.val) (hfit : SeedsFit .with_stmt seeds c)
    (hp : q.val < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item y)
    (hB : ListSpec st toks src .block compound.parse_block y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.with_clauses src s q y ⦃ r s' => Good toks s' ∧ Grow s s' ∧ WcHit toks q r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      AgreeG (Fw st (specSrc src) (specToks toks) fl c q.val) f
        (QWt st (specSrc src) (specToks toks) fl (viewOf s')) (viewOf s').Big r ⦄ := by
  unfold compound.with_clauses
  step with par_head_spec st toks src seeds hr he y f hf q (SeedsFit.later hfit (by scalar_tac)) hp hW s hg hml
    hm hms as ⟨r, s1, g1, g2, g3, g4, g5⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact eventually_bind (g5 _ _) (eventually_const (fun n => rfl))
      | TooDeep o =>
        show (FaF st (specSrc src) (specToks toks) fl c q.val f).bind _ = none
        rw [show FaF st (specSrc src) (specToks toks) fl c q.val f = none from g5 _ _]
        rfl
      | TooLarge => exact g5
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      have hst := plain_stage_spec st toks src seeds hr he y f hf fl c q hcq hfit hp hW hB none
        (fun t h => by cases h) s1 g1 (by rw [g2.1]; exact hml) g4.1 g4.2
      refine WP.spec_mono hst ?_
      rintro ⟨r', s'⟩ ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, g2.trans a2, a3, a4,
        agreeG_next (sq_mono st _ _ _ _ _) (g5 _ _) (agreeG_last a5)⟩
    | some head =>
      simp only []
      obtain ⟨gh1, gh2⟩ := g3
      obtain ⟨a1, a2, a3, o, L, hmL, hI, hIn⟩ := g5
      have hlt := notEof_lt he gh2
      step with hB seeds s1 head.«end» he (SeedsFit.later hfit (by scalar_tac)) g1 hlt
        (by rw [g2.1]; exact hml) g4.1 g4.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
      have hS := stage_block st (specSrc src) (specToks toks) parHead (parTailL fl) (parTailA fl)
        (fun n acc e => sq_parTail st _ _ fl n acc e) (forPre fl c) [.tok a1, .list L, o, .tok a2, .tok a3]
        q.val head.«end».val f (y.val / 2) hf (fun rest acc x h => hI rest acc x h)
        (fun rest acc h => hIn rest acc h) (viewOf s2) r2 b6
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, ?_⟩
          exact agreeG_first (agreeG_of_stage st (specSrc src) (specToks toks) head _ hS
            (fun bs body hmb => ⟨Spec.nodesOf L, bs, hmL.grow b2.2, hmb,
              fun p e => with_par_action st _ _ fl c a1 a2 a3 o L bs p e⟩) (by simp)) (by simp)
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only []
          have hst := plain_stage_spec st toks src seeds hr he y f hf fl c q hcq hfit hp hW hB (some head.«end»)
            (fun t h => by cases h; exact hS.2) s2 b1 (by rw [b2.1, g2.1]; exact hml) b5 b7
          refine WP.spec_mono hst ?_
          rintro ⟨r', s'⟩ ⟨d1, d2, d3, d4, d5⟩
          exact ⟨d1, g2.trans (b2.trans d2), d3, d4,
            agreeG_next (sq_mono st _ _ _ _ _) hS.1 (agreeG_last d5)⟩
        | some body =>
          simp only []
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, ⟨?_, b4⟩, ⟨b5, b7⟩, ?_⟩
          · have := b3.1
            scalar_tac
          · exact agreeG_first (agreeG_of_stage st (specSrc src) (specToks toks) head _ hS
              (fun bs body hmb => ⟨Spec.nodesOf L, bs, hmL.grow b2.2, hmb,
                fun p e => with_par_action st _ _ fl c a1 a2 a3 o L bs p e⟩) (by simp)) (by simp)

end seedbed_python.parser
