import Proofs.Parser.ListRepeat
import Proofs.Parser.StatementStop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem MeansAll.lt {l : View} {ids : List tree.NodeId} {vs : List Spec.Node} (h : MeansAll l ids vs) :
    ∀ id ∈ ids, id.val < l.nodes.length := by
  obtain ⟨K, hK⟩ := h
  have h1 := hK (K + 1) (by scalar_tac)
  clear hK
  induction ids generalizing vs with
  | nil => intro id hid; simp at hid
  | cons a rest ih =>
    intro id hid
    simp only [List.mapM_cons] at h1
    cases hm : meaning l (K + 1) a with
    | none => simp [hm] at h1
    | some v =>
      simp only [hm] at h1
      cases hr : rest.mapM (meaning l (K + 1)) with
      | none => simp [hr] at h1
      | some vs' =>
        rcases List.mem_cons.mp hid with rfl | hmem
        · unfold meaning at hm
          cases hn : l.nodes[id.val]? with
          | none => simp [hn] at hm
          | some n => exact (List.getElem?_eq_some_iff.mp hn).1
        · exact ih hr id hmem

def SeqL (toks : alloc.vec.Vec token.Token) (pos0 : Usize) (q : Sequence) : Prop :=
  q.items.val.length + pos0.val ≤ q.«end».val ∧ q.«end».val ≤ toks.val.length

theorem notEof_lt {toks : alloc.vec.Vec token.Token} (he : EndsEof toks) {e : Nat} (h : NotEof toks e) :
    e < toks.val.length := by
  obtain ⟨h0, hk⟩ := he
  obtain ⟨hpos, hlt, hl⟩ := h
  by_contra hc
  have : e - 1 = toks.val.length - 1 := by scalar_tac
  simp only [this] at hl
  exact hl hk

def RepPostS (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (f : Nat) (pos0 : Usize) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqL toks pos0 q' ∧ q.«end».val ≤ q'.«end».val ∧ (q'.«end».val = q.«end».val ∨ NotEof toks q'.«end».val) ∧
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ CollectsL (viewOf s') ids acc' ∧
        (acc' = [] → q'.«end».val = q.«end».val) ∧ (acc' ≠ [] → q.«end».val < q'.«end».val) ∧
        IterAns (StepN src toks N) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepN src toks N) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepN src toks N) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big


theorem ends_statements_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.ends_statements s pos b ⦃ stop => stop = true →
      Eventually (fun n => StepN src toks .statement n pos.val) .fail ⦄ := by
  unfold statement.ends_statements
  split
  · step with at_kind_spec s pos .Dedent
      (fun k => by cases k <;> simp [token.TokenKind.read_discriminant]) as ⟨d, hd⟩
    split
    · rename_i h
      obtain ⟨hlt, hk⟩ := hd.mp h
      simp only [WP.spec_ok, true_implies]
      exact statement_stop (specSrc src) _ _ .Dedent (kindAt_of_at toks s _ _ hg.1 hlt hk) (.inl rfl)
    · step with at_kind_spec s pos .EndOfFile
        (fun k => by cases k <;> simp [token.TokenKind.read_discriminant]) as ⟨e, he⟩
      rename_i h
      obtain ⟨hlt, hk⟩ := he.mp h
      exact statement_stop (specSrc src) _ _ .EndOfFile (kindAt_of_at toks s _ _ hg.1 hlt hk) (.inr rfl)
  · simp

theorem repeat_statement_loop_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit .statement seeds e)
    (hP : ListSpec toks src .statement statement.parse_statement y) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqL toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      statement.repeat_statement_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostS toks src seeds .statement f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    rw [repeat_statement_eq]
    step with ends_statements_spec toks src s q.«end» y hgd as ⟨stop, hstop⟩
    split
    · rename_i h
      step*
      refine ⟨hgd, Grow.refl _, hq, Nat.le_refl _, Or.inl rfl, hm, hms, [], [], by simp, .nil,
        fun _ => rfl, fun hn => absurd rfl hn, ?_⟩
      rw [List.append_nil]
      exact iterAns_fail (StepN src toks .statement) (hstop h)
    step with hP seeds s q.«end» he (hfitE q.«end».val hpe) hgd hlt hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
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
        | InvalidSyntax o => exact iterAns_error _ (ev_run a6)
        | TooDeep o => exact iterNone_here _ (run_none_of_parseRule (parseRule_none_le _ _ hf a6))
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        refine ⟨a1, a2, hq, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
          fun h => absurd rfl h, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepN src toks .statement) (ev_run a6)
      | some hit =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := a6
        have hev : Eventually (fun n => StepN src toks .statement n q.«end».val)
            (.ok (.val (.nodes vs)) hit.«end».val) := ev_run hsa
        obtain ⟨h1', h2', h3', h4'⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          have hneof := notEof_lt he a4
          have hcap : q.items.val.length + (alloc.vec.Vec.deref hit.value).length ≤ Usize.max := by
            simp only [vec_deref_length]
            rcases h3' with h | h <;> scalar_tac
          step with seq_extend_content q.items (alloc.vec.Vec.deref hit.value) hcap as ⟨v1, hv1⟩
          have hv1' : v1.val = q.items.val ++ hit.value.val := by
            simpa [alloc.vec.Vec.deref] using hv1
          step with ih s1 ⟨v1, hit.«end»⟩ (acc ++ [.val (.nodes vs)])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac) hneof
            (by
              refine ⟨?_, h2'⟩
              simp only [hv1']
              simp only [List.length_append]
              rcases h3' with h | h <;> scalar_tac)
            a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : MeansAll (viewOf s3) hit.value.val vs := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids2, acc2, c6, c7, c8, c9, c10⟩ =>
            simp only [] at c1 c2 c3 c6 c8 c9 c10
            refine ⟨c1, by scalar_tac, Or.inr ?_, c4, c5, hit.value.val ++ ids2, .val (.nodes vs) :: acc2, ?_,
              .cons hmv3 c7, fun h => by simp at h, fun _ => by scalar_tac, ?_⟩
            · rcases c3 with h | h
              · rw [h]; exact a4
              · exact h
            · simp only [hv1'] at c6
              rw [c6]
              simp
            · have e' : acc ++ [Spec.PTree.val (.nodes vs)] ++ acc2 =
                  acc ++ Spec.PTree.val (.nodes vs) :: acc2 := by simp
              rw [e'] at c10
              exact iterAns_next _ hev hgt' h2' c10
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev hgt' h2' c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (mono_run _ _ q.«end».val .statement) hev hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
            fun h => absurd rfl h, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepN src toks .statement) hev (by scalar_tac)

end seedbed_python.parser
