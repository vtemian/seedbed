import Proofs.Parser.MatchStmtRest
import Proofs.Parser.LambdaStarSeq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_rest (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (pos : Usize) (subject : Hit tree.NodeId) (hpe : pos.val < subject.«end».val)
    (hfit : SeedsFit .match_stmt seeds pos.val)
    (hC : StmtSpec st toks src .case_block pattern.parse_case_block x)
    (sv : Spec.Node) (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hsm : Means (viewOf s) subject.value sv) :
    matchRestM src s x pos subject ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n matchItems
          [.tok pos.val, .val (.node sv)] subject.«end».val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .match_stmt pos.val nodes (.alt 0 t) hit)
        s r s' ⦄ := by
  have ht := hg.1
  unfold matchRestM
  step with at_kind_spec s subject.«end» .Colon
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
  split
  · rename_i hbt
    obtain ⟨hlt1, hkk1⟩ := hb1.mp hbt
    have hk0 := kindAt_of_at toks s subject.«end».val .Colon ht hlt1 hkk1
    have hn1 := next_lt_at he ht hlt1 hkk1 (by simp)
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = subject.«end».val + 1 := hi1
    step with at_kind_spec s i1 .Newline
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
    split
    · rename_i hbt2
      obtain ⟨hlt2, hkk2⟩ := hb2.mp hbt2
      have hk1 := kindAt_of_at toks s i1.val .Newline ht hlt2 hkk2
      rw [hi1'] at hk1
      have hn2 := next_lt_at he ht hlt2 hkk2 (by simp)
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = subject.«end».val + 1 + 1 := by scalar_tac
      step with at_kind_spec s i2 .Indent
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b3, hb3⟩
      split
      · rename_i hbt3
        obtain ⟨hlt3, hkk3⟩ := hb3.mp hbt3
        have hk2 := kindAt_of_at toks s i2.val .Indent ht hlt3 hkk3
        rw [hi2'] at hk2
        have hn3 := next_lt_at he ht hlt3 hkk3 (by simp)
        step as ⟨first, hfirst⟩
        have hf3 : first.val = subject.«end».val + 1 + 1 + 1 := by scalar_tac
        have hflt : first.val < toks.val.length := by scalar_tac
        unfold pattern.repeat_case_block
        step with repeat_case_block_loop_step st toks src seeds hr he x f first hf
          (fun e he' => SeedsFit.later hfit (by scalar_tac)) hC (toks.val.length - first.val + 1) s
          ⟨alloc.vec.Vec.new tree.NodeId, first⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _) hflt
          (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r2, s2, g1, g2, g3⟩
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
            refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
            refine agree_three st _ _ _ _ _ _ hk0 hk1 hk2 ?_
            cases e with
            | InvalidSyntax o =>
              have g3' : IterAns (StepN st src toks .case_block) toks.val.length []
                  (subject.«end».val + 1 + 1 + 1) .error := by rw [← hf3]; exact g3
              exact ev_plus_err st src toks .case_block [.tok .Dedent] _ _ g3'
            | TooDeep o =>
              have g3' : IterNone (StepN st src toks .case_block) f []
                  (subject.«end».val + 1 + 1 + 1) := by rw [← hf3]; exact g3
              exact none_plus_here st src toks .case_block [.tok .Dedent] _ _ _ g3'
            | TooLarge => exact g3
        | Continue q =>
          simp only [unbranch] at hcf2
          subst hcf2
          obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
          simp only [] at c1 c2 c3 c6 c8 c9 c10
          have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
          rw [hnew, List.nil_append] at c6
          simp only [List.nil_append] at c10
          rw [hf3] at c8 c9 c10
          simp only []
          split
          · rename_i heq
            have hacc : acc' = [] := by
              by_contra hne
              have := c9 hne
              have heq' : q.«end».val = first.val := by rw [heq]
              scalar_tac
            subst hacc
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            refine ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
            refine agree_three st _ _ _ _ _ _ hk0 hk1 hk2 ?_
            have hend : q.«end».val = subject.«end».val + 1 + 1 + 1 := c8 rfl
            rw [hend] at c10
            exact ev_plus_empty st src toks .case_block [.tok .Dedent] _ _ _ (by simpa using c10)
          · rename_i hne
            obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
              cases acc' with
              | nil =>
                have hne' : q.«end».val ≠ first.val := fun h => hne (UScalar.eq_of_val_eq h)
                exact absurd (c8 rfl) (by scalar_tac)
              | cons a rest => exact ⟨a, rest, rfl⟩
            subst hacc
            have hmeans := c7.meansAll
            rw [← c6] at hmeans
            have hneof : NotEof toks q.«end».val := by
              rcases c3 with h | h
              · have hne' : q.«end».val ≠ first.val := fun h' => hne (UScalar.eq_of_val_eq h')
                exact absurd h (by scalar_tac)
              · exact h
            have hltq := notEof_lt he hneof
            have hI : IterAns (StepN st src toks .case_block) toks.val.length []
                (subject.«end».val + 1 + 1 + 1) (.ok (.list (a' :: rest)) q.«end».val) := by
              simpa using c10
            step with at_kind_spec s2 q.«end» .Dedent
              (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b4, hb4⟩
            split
            · rename_i hbt4
              obtain ⟨hlt4, hkk4⟩ := hb4.mp hbt4
              have hkD := kindAt_of_at toks s2 q.«end».val .Dedent g1.1 hlt4 hkk4
              have hsol : q.«end».val + 1 - 1 = q.«end».val := by scalar_tac
              step with add_list_content toks s2 (alloc.vec.Vec.deref q.items) g1 hr
                as ⟨r3, s3, a1, a2, a3, a4, a5⟩
              step as ⟨cf3, hcf3⟩
              cases cf3 with
              | Break residual =>
                cases residual with
                | Ok y => exact nomatch y
                | Err e' =>
                  simp only [unbranch] at hcf3
                  subst hcf3
                  step*
                  obtain ⟨he', hbig⟩ := a4 e' rfl
                  subst he'
                  obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
                  exact ⟨a1, g2.trans a2, trivial, trivial, trivial, hbig⟩
              | Continue val3 =>
                simp only [unbranch] at hcf3
                subst hcf3
                obtain ⟨e3, st3, ln3⟩ := a5 val3 rfl
                step as ⟨i3, hi3⟩
                step with finish_solid_range toks s3 (.Stmt (.Match subject.value val3)) pos i3 a1 hr
                  as ⟨r5, s5, f1, f2, f3, f4⟩
                have hsub23 : (viewOf s2).Sub (viewOf s3) := a2.2
                rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
                · exact ⟨f1, g2.trans (a2.trans f2), trivial, trivial, trivial, hbig⟩
                · have hmem : s5.memo = s2.memo := by rw [f3, a3]
                  have hgrow : Grow s s5 := g2.trans (a2.trans f2)
                  have hid' : id.val < s5.arena.nodes.val.length := by
                    have := congrArg (fun v : View => v.nodes.length) hv
                    simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
                    rw [hid]
                    scalar_tac
                  refine ⟨f1, hgrow, ⟨by scalar_tac, by scalar_tac, hid'⟩, ?_,
                    ⟨by rw [hmem]; exact MemoCorrect.grow c4 (a2.trans f2).2, by rw [hmem]; exact c5⟩,
                    .seq [.tok pos.val, .val (.node sv), .tok subject.«end».val,
                      .tok (subject.«end».val + 1), .tok (subject.«end».val + 1 + 1), .list (a' :: rest),
                      .tok q.«end».val], ?_, ?_⟩
                  · show NotEof toks i3.val
                    have hi3' : i3.val - 1 = q.«end».val := by scalar_tac
                    refine ⟨by scalar_tac, ?_⟩
                    simp only [hi3']
                    have hkt : (toks.val[q.«end».val]'hltq).kind = .Dedent := by
                      have := g1.1
                      subst this
                      exact hkk4
                    exact ⟨hltq, by rw [hkt]; simp⟩
                  · refine agree_three_ev st _ _ _ _ _ hk0 hk1 hk2 ?_
                    refine ev_plus_ok st src toks .case_block _ _ _ _ _ _ _ hI ?_
                    refine ev_tok_yes st _ _ _ _ _ _ hkD (eventually_const (fun n => ?_))
                    have hi3' : i3.val = q.«end».val + 1 := hi3
                    simp [SQ_nil, hi3']
                  · refine ⟨_, match_actions st (specSrc src) (specToks toks) pos.val i3.val pos.val
                      subject.«end».val (subject.«end».val + 1) (subject.«end».val + 1 + 1) q.«end».val
                      sv _, ?_⟩
                    obtain ⟨k1, hk1'⟩ := hsm
                    obtain ⟨K2, hK2⟩ := hmeans
                    obtain ⟨K, hl1, hl2⟩ : ∃ K, k1 ≤ K ∧ K2 ≤ K := ⟨max k1 K2, by scalar_tac, by scalar_tac⟩
                    have hsubS : (viewOf s).Sub (viewOf s3) := (g2.trans a2).2
                    have m1 := meaning_le_gen hsubS k1 K hl1 subject.value sv hk1'
                    have m2 := listMapM_le (fun a => meaning_le_gen hsub23 K2 K hl2 a) _ _
                      (hK2 K2 (Nat.le_refl _))
                    have el3 : (viewOf s3).lists = (viewOf s2).lists ++ q.items.val := by
                      rw [e3]; simp [alloc.vec.Vec.deref]
                    have hdl : (alloc.vec.Vec.deref q.items).val.length = q.items.val.length := by
                      simp [alloc.vec.Vec.deref]
                    have sb : slice (viewOf s3).lists val3.start.val val3.len.val = some q.items.val := by
                      rw [st3, ln3, hdl, el3]
                      exact slice_append _ _
                    have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
                    have hmm := match_stmt_means (viewOf s3) id subject.value val3 ⟨a, c⟩ sv
                      (Spec.nodesOf (a' :: rest)) q.items.val K hnode m1 sb m2
                    rw [hv]
                    have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val i3.val := by
                      rw [extra_eq_solidStop toks pos.val i3.val (by scalar_tac)]
                      have ht3 : s3.tokens.val = toks.val := by rw [a1.1]
                      simp only [ht3] at ha hc
                      simp only [specSpan, ha, hc]
                    rw [hsp] at hmm
                    exact hmm
            · rename_i hbt4
              have hkD := kindAt_of_not_at toks s2 q.«end».val .Dedent g1.1 (fun h => hbt4 (hb4.mpr h))
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              refine ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
              refine agree_three st _ _ _ _ _ _ hk0 hk1 hk2 ?_
              exact ev_plus_ok st src toks .case_block _ _ _ _ _ _ _ hI (ev_tok_no st _ _ _ _ _ _ hkD)
      · rename_i hbt3
        have hk2 := kindAt_of_not_at toks s i2.val .Indent ht (fun h => hbt3 (hb3.mpr h))
        rw [hi2'] at hk2
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_three_miss2 st _ _ _ _ _ hk0 hk1 hk2⟩
    · rename_i hbt2
      have hk1 := kindAt_of_not_at toks s i1.val .Newline ht (fun h => hbt2 (hb2.mpr h))
      rw [hi1'] at hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_three_miss1 st _ _ _ _ _ hk0 hk1⟩
  · rename_i hbt
    have hk0 := kindAt_of_not_at toks s subject.«end».val .Colon ht (fun h => hbt (hb1.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_tok_no st _ _ _ _ _ _ hk0⟩

end seedbed_python.parser
