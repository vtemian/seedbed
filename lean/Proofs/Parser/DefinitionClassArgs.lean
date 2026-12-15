import Proofs.Parser.DefinitionFinish
import Proofs.Parser.PrimaryCallTail
import Proofs.Parser.WithStmtClauses
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def classGroup : List (Spec.Peg Spec.Rule) := [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar]

def GroupAns (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p f : Nat) (nodes : View) :
    core.result.Result (Option (Hit definition.ClassArguments)) error.ParseError → Prop
  | .Ok none => Eventually (fun n => SQ st src toks n classGroup [] p) .fail
  | .Ok (some hit) => ∃ t bs ks,
      Eventually (fun n => SQ st src toks n classGroup [] p) (.ok t hit.«end».val) ∧
      Spec.classArgumentsOf (.opt (some t)) = some (bs, ks) ∧
      MeansAll nodes hit.value.bases.val bs ∧ MeansAll nodes hit.value.keywords.val ks
  | .Err (.InvalidSyntax _) => Eventually (fun n => SQ st src toks n classGroup [] p) .error
  | .Err (.TooDeep _) => SQ st src toks f classGroup [] p = none
  | .Err .TooLarge => nodes.Big

theorem class_arguments_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hfit : ∀ q, pos.val < q → SeedsFit .arguments seeds q)
    (hAr : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    definition.class_arguments src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      GroupAns st (specSrc src) (specToks toks) pos.val f (viewOf s') r ⦄ := by
  have ht := hg.1
  unfold definition.class_arguments
  step with at_kind_spec s pos .Lpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hk
    step as ⟨i, hi⟩
    have hip : i.val < toks.val.length := by
      have := next_lt_at he ht hlt hk (by simp)
      scalar_tac
    step with hAr seeds s i he (hfit i.val (by scalar_tac)) hg hip hml hm hms as ⟨r1, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi] at g6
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
        | InvalidSyntax o =>
          exact ev_tok_yes st _ _ .Lpar _ _ pos.val hk' (optref_error_ev st _ _ .arguments _ _ _ (ev_run g6))
        | TooDeep o =>
          have h0 := run_none_of_parseRule (parseRule_none_le st _ _ hf g6)
          exact sq_tok_none st _ _ .Lpar _ _ _ _ hk' (optref_none st _ _ .arguments _ _ _ _ h0)
        | TooLarge => exact g6
    | Continue val1 =>
      simp only [unbranch] at hcf
      subst hcf
      cases val1 with
      | none =>
        simp only []
        have hev := ev_run g6
        step with at_kind_spec s2 i .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
          have hk2' := kindAt_of_at toks s2 i.val .Rpar g1.1 hlt2 hk2
          have hca : definition.class_arguments_of (alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId) =
              ok ⟨alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId⟩ := rfl
          simp only [hca, bind_ok]
          step as ⟨i1, hi1⟩
          step as ⟨r3, hr3⟩
          obtain rfl := hr3
          have hlen : s2.tokens.val.length = toks.val.length := by rw [g1.1]
          have hk2'' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Rpar := by rw [← hi]; exact hk2'
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac⟩, ⟨g5, g7⟩, ?_⟩
          refine ⟨.seq [.tok pos.val, .opt none, .tok (pos.val + 1)], [], [], ?_, rfl, ?_, ?_⟩
          · change Eventually _ (Spec.Res.ok _ i1.val)
            rw [show i1.val = pos.val + 1 + 1 by scalar_tac]
            refine ev_tok_yes st _ _ .Lpar _ _ pos.val hk' ?_
            refine opt_ref_none_ev st _ _ .arguments _ _ _ hev ?_
            exact ev_tok_yes st _ _ .Rpar _ _ (pos.val + 1) hk2'' (eventually_const (fun n => by simp [SQ_nil]))
          · simpa [alloc.vec.Vec.new] using MeansAll.nil _
          · simpa [alloc.vec.Vec.new] using MeansAll.nil _
        · rename_i hb2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit definition.ClassArguments))›
          have hn2 := kindAt_of_not_at toks s2 i.val .Rpar g1.1 (fun h => hb2 (hbb2.mpr h))
          refine ⟨g1, g2, trivial, ⟨g5, g7⟩, ?_⟩
          refine ev_tok_yes st _ _ .Lpar _ _ pos.val hk' ?_
          refine opt_ref_none_ev st _ _ .arguments _ _ _ hev ?_
          have hn2' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Rpar := by rw [← hi]; exact hn2
          exact ev_tok_no st _ _ .Rpar _ _ (pos.val + 1) hn2'
      | some hit =>
        rcases hit with ⟨⟨v, v1⟩, e⟩
        simp only []
        obtain ⟨xs, ks, hsa, hma, hmk⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33, g34⟩ := g3
        dsimp only at g31 g32 hma hmk hsa hev
        step with at_kind_spec s2 e .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
          have hk2' := kindAt_of_at toks s2 e.val .Rpar g1.1 hlt2 hk2
          have hca : definition.class_arguments_of (v, v1) = ok ⟨v, v1⟩ := rfl
          simp only [hca, bind_ok]
          step as ⟨i1, hi1⟩
          step as ⟨r3, hr3⟩
          obtain rfl := hr3
          have hlen : s2.tokens.val.length = toks.val.length := by rw [g1.1]
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac⟩, ⟨g5, g7⟩, ?_⟩
          refine ⟨.seq [.tok pos.val, .opt (some (.val (.args xs ks))), .tok e.val], xs, ks, ?_, rfl, ?_, ?_⟩
          · change Eventually _ (Spec.Res.ok _ i1.val)
            rw [show i1.val = e.val + 1 by scalar_tac]
            refine ev_tok_yes st _ _ .Lpar _ _ pos.val hk' ?_
            refine opt_ref_some_ev st _ _ .arguments _ _ _ _ _ hev ?_
            exact ev_tok_yes st _ _ .Rpar _ _ e.val hk2' (eventually_const (fun n => by simp [SQ_nil]))
          · exact hma
          · exact hmk
        · rename_i hb2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit definition.ClassArguments))›
          have hn2 := kindAt_of_not_at toks s2 e.val .Rpar g1.1 (fun h => hb2 (hbb2.mpr h))
          refine ⟨g1, g2, trivial, ⟨g5, g7⟩, ?_⟩
          refine ev_tok_yes st _ _ .Lpar _ _ pos.val hk' ?_
          refine opt_ref_some_ev st _ _ .arguments _ _ _ _ _ hev ?_
          exact ev_tok_no st _ _ .Rpar _ _ e.val hn2
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit definition.ClassArguments))›
    have hn1 : Spec.kindAt (specToks toks) pos.val ≠ some .Lpar :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, ⟨hm, hms⟩, ev_tok_no st _ _ .Lpar _ _ pos.val hn1⟩

end seedbed_python.parser
