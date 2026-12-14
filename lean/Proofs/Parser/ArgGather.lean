import Proofs.Parser.KwargsRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev argX : Spec.Peg Spec.Rule :=
  .choice [.ref .assignment_expression, .seq [.ref .expression, .notAhead (.tok .ColonEqual)]]

abbrev elemA : Spec.Peg Spec.Rule :=
  .choice [.ref .starred_expression, .seq [argX, .notAhead (.tok .Equal)]]

def GA (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.afterSep (Spec.exec (specSrc src) (specToks toks)
    (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.tok .Comma) e)
    (fun q' => Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] elemA q')

theorem ga_mono (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (e : Nat) :
    Mono (fun n => GA st src toks n e) := by
  intro n m h
  unfold GA
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

theorem ga_yes (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e = some .Comma) :
    GA st src toks n e = cx st (specSrc src) (specToks toks) (e + 1) n elemA := by
  simp [GA, cx, Spec.exec, Spec.afterSep, hk]

theorem ga_no (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e ≠ some .Comma) :
    GA st src toks n e = some .fail := by
  simp [GA, Spec.exec, Spec.afterSep, hk]

def SepQA (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, Spec.argumentNode t = some v ∧ Means nodes hit.value v

inductive CollectsA (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsA vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {t : Spec.PTree Spec.Value} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → Spec.argumentNode t = some v → CollectsA vw ids acc → CollectsA vw (id :: ids) (t :: acc)

theorem CollectsA.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsA vw ids acc) (hs : vw.Sub vw') : CollectsA vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm hn _ ih => exact .cons (hm.grow hs) hn ih

theorem CollectsA.nil_iff {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsA vw ids acc) : ids = [] ↔ acc = [] := by
  cases h <;> simp

theorem CollectsA.mapM {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsA vw ids acc) :
    ∃ k, ∀ k', k ≤ k' → ids.mapM (meaning vw k') = some (Spec.argumentNodes acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons hm hn _ ih =>
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun k' hk' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 k' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 k' (by scalar_tac), Spec.argumentNodes, hn]
    rfl

def RepPostA (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ (ids ≠ [] → q.«end».val < q'.«end».val) ∧
        CollectsA (viewOf s') ids acc' ∧
        IterAns (GA st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GA st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (GA st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_loop_stepA (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : Separated) (g : RuleFn) (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, parser.separated_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => GA st src toks n e.val) f SepQA) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → SeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      repeat_separated_loop src s y which q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostA st toks src seeds f q acc s' r ⦄ := by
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
        exact iterAns_fail (GA st src toks) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, hnode, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        have hev' : Eventually (fun n => GA st src toks n q.«end».val) (.ok _ hit.«end».val) := hev
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          step as ⟨items1, hitems1⟩
          step with ih s1 ⟨items1, hit.«end»⟩ (acc ++ [t])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold SeqOk; simp only [hitems1, List.length_append, List.length_singleton]; exact ⟨h2, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, hit.value :: ids,
              t :: acc', ?_, fun _ => by simp only [] at c2; scalar_tac, .cons hmv3 hnode c7, ?_⟩
            · simp only [] at c6
              rw [c6, hitems1]
              simp
            · have e : acc ++ [t] ++ acc' = acc ++ t :: acc' := by simp
              rw [e] at c8
              exact iterAns_next _ hev' hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (ga_mono st src toks q.«end».val) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (GA st src toks) hev' (by scalar_tac)




section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

def gatherKA (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => (Spec.iterate (GA st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_gatherA (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p =
      (cx st (specSrc src) (specToks toks) p n elemA).bind
        (gatherKA st src toks n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl, Spec.Peg.isCut, Bool.or_false, cx]
  rw [Option.bind_assoc]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [gatherKA, kont, SQ]
    congr 1
    funext x
    cases x <;> simp [kont, SQ]
  | fail => simp [gatherKA]
  | cutFail => simp [gatherKA]
  | error => simp [gatherKA]

theorem gIA_ok (q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (GA st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => (Spec.iterate (GA st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (by scalar_tac)

theorem gIA_error (q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (h : IterAns (GA st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => (Spec.iterate (GA st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem gIA_none (q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (h : IterNone (GA st src toks) f [t] q) :
    (Spec.iterate (GA st src toks f) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) f rest acc) = none := by
  rw [h (toks.val.length + 1)]
  rfl

theorem gatherRA_ok (p q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemA) (.ok t q))
    (h : IterAns (GA st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemA).bind
        (gatherKA st src toks n rest acc) := funext (fun n => sq_gatherA st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIA_ok st src toks q t acc' e' rest acc h hr)

theorem gatherRA_error (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemA) (.ok t q))
    (h : IterAns (GA st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) .error := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemA).bind
        (gatherKA st src toks n rest acc) := funext (fun n => sq_gatherA st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIA_error st src toks q t rest acc h)

theorem gatherRA_none (p q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemA) (.ok t q))
    (h : IterNone (GA st src toks) f [t] q) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) elemA :: rest) acc p = none := by
  rw [sq_gatherA]
  cases hr : cx st (specSrc src) (specToks toks) p f elemA with
  | none => rfl
  | some a =>
    have hu := eventually_unique (cx_mono st (specSrc src) (specToks toks) p elemA) hev f hr
    subst hu
    exact gIA_none st src toks q f t rest acc h

end


theorem meansAllA_cons {vw : View} {first : tree.NodeId} {a : Spec.Node} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (hf : Means vw first a) (h : CollectsA vw ids acc) :
    MeansAll vw (first :: ids) (a :: Spec.argumentNodes acc) := by
  obtain ⟨K1, h1⟩ := MeansAll.single hf
  obtain ⟨K2, h2⟩ := h.mapM
  refine ⟨max K1 K2, fun K' hK' => ?_⟩
  have a1 := h1 K' (Nat.le_trans (Nat.le_max_left _ _) hK')
  have a2 := h2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')
  simp only [List.mapM_cons, List.mapM_nil] at a1 ⊢
  simp only [a2]
  cases hm : meaning vw K' first with
  | none => simp [hm] at a1
  | some x =>
    simp only [hm] at a1
    simp at a1
    simp [a1]

theorem gatherA_err (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {e : error.ParseError}
    (h : Agree (fun n => cx st (specSrc src) (specToks toks) p n elemA) f Q2 L (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemA).bind
        (gatherKA st src toks n rest acc) := funext (fun n => sq_gatherA st src toks n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [Agree] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gatherA_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (h : Agree (fun n => cx st (specSrc src) (specToks toks) p n elemA) f Q2 L (.Ok none)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemA :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemA).bind
        (gatherKA st src toks n rest acc) := funext (fun n => sq_gatherA st src toks n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))



def GPostA (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value)
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ first.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = first.value :: ids ∧ (ids ≠ [] → first.«end».val < q'.«end».val) ∧
        CollectsA (viewOf s') ids acc' ∧
        IterAns (GA st src toks) toks.val.length [t0] first.«end».val
          (.ok (.list (t0 :: acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GA st src toks) toks.val.length [t0] first.«end».val .error
  | .Err (.TooDeep _) => IterNone (GA st src toks) f [t0] first.«end».val
  | .Err .TooLarge => (viewOf s').Big


end seedbed_python.parser
