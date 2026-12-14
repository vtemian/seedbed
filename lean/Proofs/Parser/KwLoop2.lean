import Proofs.Parser.KwLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def RepPostK (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (f : Nat) (q : argument.KeywordGather) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result argument.KeywordGather error.ParseError → Prop
  | .Ok q' => KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤
        q'.«end».val + (q.starred.val.length + q.keywords.val.length) ∧
      ∃ ss ks ids acc', q'.starred.val = q.starred.val ++ ss ∧ q'.keywords.val = q.keywords.val ++ ks ∧
        (ids ≠ [] → q.«end».val < q'.«end».val) ∧ Collects (viewOf s') ids acc' ∧
        KSplit (viewOf s') ss ks (Spec.seconds acc') ∧
        (∀ id ∈ ss ++ ks, id.val < (viewOf s').nodes.length) ∧
        IterAns (StepF st src toks .Comma N) toks.val.length acc q.«end».val
          (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepF st src toks .Comma N) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepF st src toks .Comma N) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_kw_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : argument.KeywordItem) (g : RuleFn) (N : Spec.Rule)
    (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, argument.comma_keyword_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt .Comma N))
        f (SepQ e.val))
    (hshape : ∀ m p q v, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (m + 1) [] p N =
      some (.ok (.val (.node v)) q) →
      (Spec.kindAt (specToks toks) p = some .Star ∧ Spec.isStarred v = true) ∨
        (Spec.kindAt (specToks toks) p ≠ some .Star ∧ Spec.isKeyword v = true)) :
    ∀ (n : Nat) (s : Parser) (q : argument.KeywordGather) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → KwSeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      argument.repeat_keywords_loop src s y which q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostK st toks src seeds N f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    unfold argument.repeat_keywords_loop
    rw [hg]
    step with hI q.«end» hpe s hgd hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨a1, a2, ?_⟩
        cases e with
        | InvalidSyntax o => exact iterAns_error _ a6
        | TooDeep o => exact iterNone_here _ a6
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        refine ⟨a1, a2, hq, Nat.le_refl _, hse, a5.1, a5.2, by scalar_tac, [], [], [], [], by simp, by simp,
          fun h => absurd rfl h, .nil, KSplit.nil _, by simp, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepF st src toks .Comma N) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, htv, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        subst htv
        have hev' : Eventually (fun n => StepF st src toks .Comma N n q.«end».val)
            (.ok (.seq [.tok q.«end».val, .val (.node v)]) hit.«end».val) := hev
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          obtain ⟨hkc, m, hrun⟩ := stepF_run st src toks N q.«end».val hit.«end».val v hev'
          step as ⟨item_pos, hip⟩
          have hsh := hshape m (q.«end».val + 1) hit.«end».val v hrun
          have hqk : KwSeqOk toks q := ⟨hq1, hq2⟩
          step with add_keyword_item_content toks s1 q item_pos hit.value hit.«end» hr hqk
            as ⟨q1, hq1e, hq1s, hq1n⟩
          have hmv1 : Means (viewOf s1) hit.value v := hmv
          have hmlt : hit.value.val < (viewOf s1).nodes.length := means_lt hmv1
          by_cases hS : ∃ h : item_pos.val < s1.tokens.val.length, (s1.tokens.val[item_pos.val]).kind = .Star
          · obtain ⟨hlt, hkk⟩ := hS
            obtain ⟨hs1, hs2⟩ := hq1s hlt hkk
            have hkS := kindAt_of_at toks s1 item_pos.val .Star a1.1 hlt hkk
            have hvS : Spec.isStarred v = true := by
              rcases hsh with ⟨-, hv⟩ | ⟨hne, -⟩
              · exact hv
              · exact absurd (by rw [← hip]; exact hkS) hne
            step with ih s1 q1 (acc ++ [.seq [.tok q.«end».val, .val (.node v)]])
              (by rw [hq1e]; scalar_tac) (by rw [hq1e]; scalar_tac)
              (by unfold KwSeqOk; rw [hq1e]; simp only [hs1, hs2, List.length_append, List.length_singleton] at *
                  exact ⟨h2, by scalar_tac⟩)
              (by unfold SolidEnd; rw [hq1e]; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2
              as ⟨r3, s3, f1, f2, f3⟩
            refine ⟨f1, a2.trans f2, ?_⟩
            have hmv3 : Means (viewOf s3) hit.value v := hmv1.grow f2.2
            match r3, f3 with
            | .Ok q3, ⟨c1, c2, c3, c4, c5, cl, ss, ks, ids, acc', c6, c6', c9, c7, c10, c11, c8⟩ =>
              have hl1 : q1.starred.val.length + q1.keywords.val.length =
                  q.starred.val.length + q.keywords.val.length + 1 := by simp [hs1, hs2]; scalar_tac
              refine ⟨c1, by rw [hq1e] at c2; scalar_tac, c3, c4, c5, by rw [hq1e] at cl; scalar_tac, hit.value :: ss, ks,
                hit.value :: ids, .seq [.tok q.«end».val, .val (.node v)] :: acc', ?_, ?_,
                fun _ => by rw [hq1e] at c2; scalar_tac, .cons hmv3 c7, ?_, ?_, ?_⟩
              · rw [c6, hs1]
                simp
              · rw [c6', hs2]
              · simp only [Spec.seconds]
                exact KSplit.star hmv3 hvS c10
              · intro id hid
                simp only [List.cons_append, List.mem_cons] at hid
                rcases hid with rfl | hid
                · exact Nat.lt_of_lt_of_le hmlt (f2.2.1.length_le)
                · exact c11 id hid
              · have e : acc ++ [Spec.PTree.seq [.tok q.«end».val, .val (.node v)]] ++ acc' =
                    acc ++ Spec.PTree.seq [.tok q.«end».val, .val (.node v)] :: acc' := by simp
                rw [e, hq1e] at c8
                exact iterAns_next _ hev' hgt' h2 c8
            | .Err (.InvalidSyntax _), c =>
              exact iterAns_next _ hev' hgt' h2 (by have c' := c; simp only [RepPostK, hq1e] at c'; exact c')
            | .Err (.TooDeep _), c =>
              exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val (preAlt .Comma N)) hev' hgt'
                (by have c' := c; simp only [RepPostK, hq1e] at c'; exact c')
            | .Err .TooLarge, c => exact c
          · obtain ⟨hs1, hs2⟩ := hq1n hS
            have hkS := kindAt_of_not_at toks s1 item_pos.val .Star a1.1 hS
            have hvK : Spec.isKeyword v = true := by
              rcases hsh with ⟨hk, -⟩ | ⟨-, hv⟩
              · exact absurd (by rw [hip]; exact hk) hkS
              · exact hv
            step with ih s1 q1 (acc ++ [.seq [.tok q.«end».val, .val (.node v)]])
              (by rw [hq1e]; scalar_tac) (by rw [hq1e]; scalar_tac)
              (by unfold KwSeqOk; rw [hq1e]; simp only [hs1, hs2, List.length_append, List.length_singleton] at *
                  exact ⟨h2, by scalar_tac⟩)
              (by unfold SolidEnd; rw [hq1e]; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2
              as ⟨r3, s3, f1, f2, f3⟩
            refine ⟨f1, a2.trans f2, ?_⟩
            have hmv3 : Means (viewOf s3) hit.value v := hmv1.grow f2.2
            match r3, f3 with
            | .Ok q3, ⟨c1, c2, c3, c4, c5, cl, ss, ks, ids, acc', c6, c6', c9, c7, c10, c11, c8⟩ =>
              have hl1 : q1.starred.val.length + q1.keywords.val.length =
                  q.starred.val.length + q.keywords.val.length + 1 := by simp [hs1, hs2]; scalar_tac
              refine ⟨c1, by rw [hq1e] at c2; scalar_tac, c3, c4, c5, by rw [hq1e] at cl; scalar_tac, ss, hit.value :: ks,
                hit.value :: ids, .seq [.tok q.«end».val, .val (.node v)] :: acc', ?_, ?_,
                fun _ => by rw [hq1e] at c2; scalar_tac, .cons hmv3 c7, ?_, ?_, ?_⟩
              · rw [c6, hs2]
              · rw [c6', hs1]
                simp
              · simp only [Spec.seconds]
                exact KSplit.kw hmv3 hvK c10
              · intro id hid
                simp only [List.mem_append, List.mem_cons] at hid
                rcases hid with hid | rfl | hid
                · exact c11 id (List.mem_append.mpr (Or.inl hid))
                · exact Nat.lt_of_lt_of_le hmlt (f2.2.1.length_le)
                · exact c11 id (List.mem_append.mpr (Or.inr hid))
              · have e : acc ++ [Spec.PTree.seq [.tok q.«end».val, .val (.node v)]] ++ acc' =
                    acc ++ Spec.PTree.seq [.tok q.«end».val, .val (.node v)] :: acc' := by simp
                rw [e, hq1e] at c8
                exact iterAns_next _ hev' hgt' h2 c8
            | .Err (.InvalidSyntax _), c =>
              exact iterAns_next _ hev' hgt' h2 (by have c' := c; simp only [RepPostK, hq1e] at c'; exact c')
            | .Err (.TooDeep _), c =>
              exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val (preAlt .Comma N)) hev' hgt'
                (by have c' := c; simp only [RepPostK, hq1e] at c'; exact c')
            | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, by scalar_tac, [], [], [], [], by simp, by simp,
            fun h => absurd rfl h, .nil, KSplit.nil _, by simp, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepF st src toks .Comma N) hev' (by scalar_tac)

end seedbed_python.parser
