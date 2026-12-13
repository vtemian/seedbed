import Proofs.Parser.SliceRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev elemS : Spec.Peg Spec.Rule := .choice [.ref .slice, .ref .starred_expression]

def GS (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.afterSep (Spec.exec (specSrc src) (specToks toks)
    (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.tok .Comma) e)
    (fun q' => Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] elemS q')

theorem gs_mono (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (e : Nat) :
    Mono (fun n => GS st src toks n e) := by
  intro n m h
  unfold GS
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

theorem gs_yes (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e = some .Comma) :
    GS st src toks n e = cx st (specSrc src) (specToks toks) (e + 1) n elemS := by
  simp [GS, cx, Spec.exec, Spec.afterSep, hk]

theorem gs_no (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e ≠ some .Comma) :
    GS st src toks n e = some .fail := by
  simp [GS, Spec.exec, Spec.afterSep, hk]

def SepQS (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ j v, t = .alt j (.val (.node v)) ∧ Means nodes hit.value v

inductive CollectsS (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsS vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {j : Nat} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsS vw ids acc → CollectsS vw (id :: ids) (.alt j (.val (.node v)) :: acc)

theorem CollectsS.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsS vw ids acc) (hs : vw.Sub vw') : CollectsS vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsS.nil_iff {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsS vw ids acc) : ids = [] ↔ acc = [] := by
  cases h <;> simp

theorem CollectsS.mapM {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsS vw ids acc) :
    ∃ k, ∀ k', k ≤ k' → ids.mapM (meaning vw k') = some (Spec.altNodes acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons hm _ ih =>
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun k' hk' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 k' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 k' (by scalar_tac), Spec.altNodes]
    rfl

def RepPostSl (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ (ids ≠ [] → q.«end».val < q'.«end».val) ∧
        CollectsS (viewOf s') ids acc' ∧
        IterAns (GS st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GS st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (GS st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_loop_stepS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : Separated) (g : RuleFn) (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, parser.separated_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => GS st src toks n e.val) f SepQS) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → SeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      repeat_separated_loop src s y which q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostSl st toks src seeds f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    unfold repeat_separated_loop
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
        refine ⟨a1, a2, hq, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (GS st src toks) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, j, v, htv, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        subst htv
        have hev' : Eventually (fun n => GS st src toks n q.«end».val) (.ok _ hit.«end».val) := hev
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          step as ⟨items1, hitems1⟩
          step with ih s1 ⟨items1, hit.«end»⟩ (acc ++ [.alt j (.val (.node v))])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold SeqOk; simp only [hitems1, List.length_append, List.length_singleton]; exact ⟨h2, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, hit.value :: ids,
              .alt j (.val (.node v)) :: acc', ?_, fun _ => by simp only [] at c2; scalar_tac, .cons hmv3 c7, ?_⟩
            · simp only [] at c6
              rw [c6, hitems1]
              simp
            · have e : acc ++ [Spec.PTree.alt j (.val (.node v))] ++ acc' =
                  acc ++ Spec.PTree.alt j (.val (.node v)) :: acc' := by simp
              rw [e] at c8
              exact iterAns_next _ hev' hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (gs_mono st src toks q.«end».val) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (GS st src toks) hev' (by scalar_tac)


end seedbed_python.parser
