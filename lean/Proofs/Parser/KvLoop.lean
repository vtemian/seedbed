import Proofs.Parser.KvGather
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem cx_ref (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (N : Spec.Rule) :
    cx st src toks p n (.ref N) = Spec.run (Spec.grammar st) src toks n [] p N := by
  simp [cx, Spec.exec, Spec.seedFor]

theorem hitOkG_shift {T : Type} [Hitty T] {toks : alloc.vec.Vec token.Token} {pos i : Usize} {s : Parser}
    {r : core.result.Result (Option (Hit T)) error.ParseError} (h : HitOkG toks i s r)
    (hp : pos.val ≤ i.val) : HitOkG toks pos s r := by
  rcases r with (_ | o) | e
  · trivial
  · exact ⟨Nat.le_trans hp h.1, h.2.1, Hitty.shift h.2.2 hp⟩
  · trivial

def SepQD (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit KvT) : Prop :=
  ∃ v, t = .val v ∧ Hitty.mean hit.value v nodes

inductive CollectsD (vw : View) :
    List (Option tree.NodeId) → List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsD vw [] [] []
  | cons {k : Option tree.NodeId} {id : tree.NodeId} {ko : Option Spec.Node} {n : Spec.Node}
      {ks : List (Option tree.NodeId)} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)} :
      MeansO vw k ko → Means vw id n → CollectsD vw ks ids acc →
        CollectsD vw (k :: ks) (id :: ids) (.val (.pair ko n) :: acc)

theorem CollectsD.grow {vw vw' : View} {ks : List (Option tree.NodeId)} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsD vw ks ids acc) (hs : vw.Sub vw') :
    CollectsD vw' ks ids acc := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (h1.grow hs) (h2.grow hs) ih

theorem MeansO.mapM {vw : View} {o : Option tree.NodeId} {ko : Option Spec.Node} (h : MeansO vw o ko) :
    ∃ K, ∀ K', K ≤ K' → o.mapM (meaning vw K') = some ko := by
  cases o with
  | none =>
    cases ko with
    | none => exact ⟨0, fun _ _ => rfl⟩
    | some _ => exact absurd h (by simp [MeansO])
  | some i =>
    cases ko with
    | none => exact absurd h (by simp [MeansO])
    | some n =>
      obtain ⟨k, hk⟩ := h
      refine ⟨k, fun K' hK' => ?_⟩
      have h1 := meaning_le_gen (View.Sub.refl vw) k K' hK' _ _ hk
      simp [Option.mapM, h1]

theorem CollectsD.keys {vw : View} {ks : List (Option tree.NodeId)} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsD vw ks ids acc) :
    ∃ K, ∀ K', K ≤ K' → ks.mapM (fun o => o.mapM (meaning vw K')) = some (Spec.pairKeys acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons h1 _ _ ih =>
    obtain ⟨k1, hk1⟩ := h1.mapM
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun K' hK' => ?_⟩
    simp only [List.mapM_cons, hk1 K' (by scalar_tac), hk2 K' (by scalar_tac), Spec.pairKeys]
    rfl

theorem CollectsD.values {vw : View} {ks : List (Option tree.NodeId)} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsD vw ks ids acc) :
    ∃ K, ∀ K', K ≤ K' → ids.mapM (meaning vw K') = some (Spec.pairValues acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons _ h2 _ ih =>
    obtain ⟨k1, hk1⟩ := h2
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun K' hK' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 K' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 K' (by scalar_tac), Spec.pairValues]
    rfl

theorem elemD_adv (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (p q : Nat)
    (t : Spec.PTree Spec.Value) (hp : p ≤ toks.val.length)
    (h : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemD) (.ok t q)) : p < q := by
  obtain ⟨n0, hn⟩ := h
  have h0 := hn n0 (Nat.le_refl _)
  have hl : p ≤ (specToks toks).length := by simpa [specToks] using hp
  simp only [elemD, cx_ref] at h0
  exact Spec.run_adv (specSrc src) (specToks toks) (Spec.grammar st) (adv := Spec.Rule.advances)
    (Spec.grammar_body_advancing st) n0 p .double_starred_kvpair hl rfl t q h0

theorem gd_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfD : SeedsFit .double_starred_kvpair seeds (pos.val + 1))
    (hK : SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair y) :
    AltSpecG st toks src seeds pos display.comma_pair y (fun n => GD st src toks n pos.val) f SepQD := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold display.comma_pair
  step with at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Comma ht hlt hkk
    step as ⟨i1, hi1⟩
    have hnx : i1.val < toks.val.length := by rw [hi1]; exact next_lt_at he ht hlt hkk (by simp)
    step with hK seeds s i1 he (by rw [hi1]; exact hfD) hg hnx hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h1
    have hF : (fun n => GD st src toks n pos.val) =
        fun n => cx st (specSrc src) (specToks toks) i1.val n elemD := by
      funext n
      rw [gd_yes st src toks n pos.val hk', hi1]
    rw [hF]
    refine ⟨c1, c2, hitOkG_shift c3 (by scalar_tac), c4, IfOk.and c5 c7, ?_⟩
    simp only [elemD, cx_ref]
    exact agreeG_of_agreesG (agreesG_fuel_le st _ _ _ _ _ hf _ c6) (fun v hit h => ⟨v, rfl, h⟩)
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => gd_no st src toks n pos.val
      (kindAt_of_not_at toks s pos.val .Comma ht (fun h => hb (hbb.mpr h))))⟩

def RepPostD (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : display.PairSequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result display.PairSequence error.ParseError → Prop
  | .Ok q' => PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ks ids acc', q'.keys.val = q.keys.val ++ ks ∧ q'.values.val = q.values.val ++ ids ∧
        (ids ≠ [] → q.«end».val < q'.«end».val) ∧ CollectsD (viewOf s') ks ids acc' ∧
        IterAns (GD st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GD st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (GD st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_loop_stepD (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpecG st toks src seeds e display.comma_pair y (fun n => GD st src toks n e.val) f SepQD) :
    ∀ (n : Nat) (s : Parser) (q : display.PairSequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → PairSeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      display.repeat_pairs_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostD st toks src seeds f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    unfold display.repeat_pairs_loop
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
        refine ⟨a1, a2, hq, Nat.le_refl _, hse, a5.1, a5.2, [], [], [], by simp, by simp, fun h => absurd rfl h,
          .nil, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (GD st src toks) a6
      | some hit =>
        rcases hit with ⟨⟨o, ni⟩, hend⟩
        simp only []
        obtain ⟨t, hev, v, htv, hmean⟩ := a6
        obtain ⟨ko, n', rfl, hmk, hmn⟩ := hmean
        subst htv
        obtain ⟨h1, h2, h3⟩ := a3
        have hev' : Eventually (fun n => GD st src toks n q.«end».val) (.ok _ hend.val) := hev
        obtain ⟨hq1, hq2, hq3⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hend.val := by scalar_tac
          step as ⟨keys1, hkeys1⟩
          step as ⟨values1, hvalues1⟩
          step with ih s1 ⟨keys1, values1, hend⟩ (acc ++ [.val (.pair ko n')])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold PairSeqOk
                simp only [hkeys1, hvalues1, List.length_append, List.length_singleton]
                exact ⟨h2, by scalar_tac, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmk3 : MeansO (viewOf s3) o ko := hmk.grow f2.2
          have hmn3 : Means (viewOf s3) ni n' := hmn.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ks, ids, acc', c6, c6', c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, o :: ks, ni :: ids,
              .val (.pair ko n') :: acc', ?_, ?_, fun _ => by simp only [] at c2; scalar_tac,
              .cons hmk3 hmn3 c7, ?_⟩
            · simp only [] at c6
              rw [c6, hkeys1]
              simp
            · simp only [] at c6'
              rw [c6', hvalues1]
              simp
            · have e : acc ++ [Spec.PTree.val (.pair ko n')] ++ acc' =
                  acc ++ Spec.PTree.val (.pair ko n') :: acc' := by simp
              rw [e] at c8
              exact iterAns_next _ hev' hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (gd_mono st src toks q.«end».val) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2, hq3⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], [], by simp, by simp,
            fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (GD st src toks) hev' (by scalar_tac)

end seedbed_python.parser
