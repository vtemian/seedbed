import Proofs.Parser.StringsLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

inductive CollectsPart (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsPart vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {i : Nat} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsPart vw ids acc → CollectsPart vw (id :: ids) (.alt i (.val (.node v)) :: acc)

theorem CollectsPart.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsPart vw ids acc) (hs : vw.Sub vw') : CollectsPart vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsPart.meansAll {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsPart vw ids acc) : MeansAll vw ids (Spec.altNodes acc) := by
  induction h with
  | nil => exact MeansAll.nil _
  | cons hm _ ih =>
    simp only [Spec.altNodes]
    exact (MeansAll.single hm).append ih

theorem mono_stepC (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (e : Nat) :
    Mono (fun n => StepC st src toks n e) := by
  have := cx_mono st (specSrc src) (specToks toks) e (.choice [.ref .fstring, .ref .string])
  simp only [stepC_exec]
  exact this

def RepPostC (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (pos0 : Usize) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqL toks pos0 q' ∧ q.«end».val ≤ q'.«end».val ∧
      (q'.«end».val = q.«end».val ∨ SolidEnd toks q'.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ CollectsPart (viewOf s') ids acc' ∧
        (acc' = [] → q'.«end».val = q.«end».val) ∧ (acc' ≠ [] → q.«end».val < q'.«end».val) ∧
        IterAns (StepC st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepC st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepC st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_string_part_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hS : ∀ p : Usize, pos0.val ≤ p.val → p.val < toks.val.length →
      AltSpec st toks src seeds p string.string_part y (fun n => StepC st src toks n p.val) f Qpart) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqL toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      string.repeat_string_part_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostC st toks src seeds f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    unfold string.repeat_string_part_loop
    step with hS q.«end» hpe hlt s hgd hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5', a6⟩ := h1
    have a5 := ifOk_fst a5'
    have a7 := ifOk_snd a5'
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
        refine ⟨a1, a2, hq, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
          fun h => absurd rfl h, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepC st src toks) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, i, v, ht, hmv⟩ := a6
        subst ht
        obtain ⟨h1', h2', h3'⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          have hneof : hit.«end».val < toks.val.length := solidEnd_lt he a4
          step as ⟨v1, hv1⟩
          step with ih s1 ⟨v1, hit.«end»⟩ (acc ++ [.alt i (.val (.node v))])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac) hneof
            (by
              refine ⟨?_, h2'⟩
              simp only [hv1, List.length_append, List.length_singleton]
              scalar_tac)
            a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids2, acc2, c6, c7, c8, c9, c10⟩ =>
            simp only [] at c1 c2 c3 c6 c8 c9 c10
            refine ⟨c1, by scalar_tac, Or.inr ?_, c4, c5, hit.value :: ids2, .alt i (.val (.node v)) :: acc2, ?_,
              .cons hmv3 c7, fun h => by simp at h, fun _ => by scalar_tac, ?_⟩
            · rcases c3 with h | h
              · rw [h]; exact a4
              · exact h
            · rw [c6, hv1]
              simp
            · have e' : acc ++ [Spec.PTree.alt i (.val (.node v))] ++ acc2 =
                  acc ++ Spec.PTree.alt i (.val (.node v)) :: acc2 := by simp
              rw [e'] at c10
              exact iterAns_next _ hev hgt' h2' c10
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev hgt' h2' c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (mono_stepC st src toks q.«end».val) hev hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
            fun h => absurd rfl h, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepC st src toks) hev (by scalar_tac)

end seedbed_python.parser
