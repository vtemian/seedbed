import Proofs.Parser.PatPairLoopEq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

variable (E : Spec.Rule) (which : pattern.PairItem)

abbrev elemP (E : Spec.Rule) : Spec.Peg Spec.Rule := .ref E

def GP (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.afterSep (Spec.exec (specSrc src) (specToks toks)
    (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.tok .Comma) e)
    (fun q' => Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (elemP E) q')

theorem gp_mono (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (e : Nat) :
    Mono (fun n => GP E st src toks n e) := by
  intro n m h
  unfold GP
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

theorem gp_yes (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e = some .Comma) :
    GP E st src toks n e = cx st (specSrc src) (specToks toks) (e + 1) n (elemP E) := by
  simp [GP, cx, Spec.exec, Spec.afterSep, hk]

theorem gp_no (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e ≠ some .Comma) :
    GP E st src toks n e = some .fail := by
  simp [GP, Spec.exec, Spec.afterSep, hk]


section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

def gatherKP (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => (Spec.iterate (GP E st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_gatherP (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p =
      (cx st (specSrc src) (specToks toks) p n (elemP E)).bind
        (gatherKP E st src toks n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl, Spec.Peg.isCut, Bool.or_false, cx]
  rw [Option.bind_assoc]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [gatherKP, kont, SQ]
    congr 1
    funext x
    cases x <;> simp [kont, SQ]
  | fail => simp [gatherKP]
  | cutFail => simp [gatherKP]
  | error => simp [gatherKP]

theorem gIP_ok (q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (GP E st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => (Spec.iterate (GP E st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (by scalar_tac)

theorem gIP_error (q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (h : IterAns (GP E st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => (Spec.iterate (GP E st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem gIP_none (q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (h : IterNone (GP E st src toks) f [t] q) :
    (Spec.iterate (GP E st src toks f) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) f rest acc) = none := by
  rw [h (toks.val.length + 1)]
  rfl

theorem gatherRP_ok (p q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) (.ok t q))
    (h : IterAns (GP E st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n (elemP E)).bind
        (gatherKP E st src toks n rest acc) := funext (fun n => sq_gatherP E st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIP_ok E st src toks q t acc' e' rest acc h hr)

theorem gatherRP_error (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) (.ok t q))
    (h : IterAns (GP E st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) .error := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n (elemP E)).bind
        (gatherKP E st src toks n rest acc) := funext (fun n => sq_gatherP E st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIP_error E st src toks q t rest acc h)

theorem gatherRP_none (p q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) (.ok t q))
    (h : IterNone (GP E st src toks) f [t] q) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) (elemP E) :: rest) acc p = none := by
  rw [sq_gatherP E]
  cases hr : cx st (specSrc src) (specToks toks) p f (elemP E) with
  | none => rfl
  | some a =>
    have hu := eventually_unique (cx_mono st (specSrc src) (specToks toks) p (elemP E)) hev f hr
    subst hu
    exact gIP_none E st src toks q f t rest acc h

end


theorem elemP_adv (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (p q : Nat)
    (t : Spec.PTree Spec.Value) (hE : Spec.Rule.advances E = true) (hp : p ≤ toks.val.length)
    (h : Eventually (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) (.ok t q)) : p < q := by
  obtain ⟨n0, hn⟩ := h
  have h0 := hn n0 (Nat.le_refl _)
  have hl : p ≤ (specToks toks).length := by simpa [specToks] using hp
  simp only [elemP, cx_ref] at h0
  exact Spec.run_adv (specSrc src) (specToks toks) (Spec.grammar st) (adv := Spec.Rule.advances)
    (Spec.grammar_body_advancing st) n0 p E hl hE t q h0

theorem pg_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfD : SeedsFit E seeds (pos.val + 1))
    (hK : SpecG st toks src E (fun src s pos b => pattern.parse_pair_item src s pos b which) y) :
    AltSpecG st toks src seeds pos (commaG which) y (fun n => GP E st src toks n pos.val) f SepQD := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold commaG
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
    have hF : (fun n => GP E st src toks n pos.val) =
        fun n => cx st (specSrc src) (specToks toks) i1.val n (elemP E) := by
      funext n
      rw [gp_yes E st src toks n pos.val hk', hi1]
    rw [hF]
    refine ⟨c1, c2, hitOkG_shift c3 (by scalar_tac), c4, IfOk.and c5 c7, ?_⟩
    simp only [elemP, cx_ref]
    exact agreeG_of_agreesG (agreesG_fuel_le st _ _ _ _ _ hf _ c6) (fun v hit h => ⟨v, rfl, h⟩)
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => gp_no E st src toks n pos.val
      (kindAt_of_not_at toks s pos.val .Comma ht (fun h => hb (hbb.mpr h))))⟩

def RepPostPat (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : display.PairSequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result display.PairSequence error.ParseError → Prop
  | .Ok q' => PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ks ids acc', q'.keys.val = q.keys.val ++ ks ∧ q'.values.val = q.values.val ++ ids ∧
        (ids ≠ [] → q.«end».val < q'.«end».val) ∧ CollectsD (viewOf s') ks ids acc' ∧
        IterAns (GP E st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GP E st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (GP E st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_loop_stepP (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpecG st toks src seeds e (commaG which) y (fun n => GP E st src toks n e.val) f SepQD) :
    ∀ (n : Nat) (s : Parser) (q : display.PairSequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → PairSeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      pattern.repeat_pair_item_loop src s y which q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostPat E st toks src seeds f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    rw [pair_loop_unfold]
    unfold pairLoopBody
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
        exact iterAns_fail (GP E st src toks) a6
      | some hit =>
        rcases hit with ⟨⟨o, ni⟩, hend⟩
        simp only []
        obtain ⟨t, hev, v, htv, hmean⟩ := a6
        obtain ⟨ko, n', rfl, hmk, hmn⟩ := hmean
        subst htv
        obtain ⟨h1, h2, h3⟩ := a3
        have hev' : Eventually (fun n => GP E st src toks n q.«end».val) (.ok _ hend.val) := hev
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
            exact iterNone_next _ (gp_mono E st src toks q.«end».val) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2, hq3⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], [], by simp, by simp,
            fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (GP E st src toks) hev' (by scalar_tac)

def GPostP (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (first : Hit KvT) (t0 : Spec.PTree Spec.Value)
    (s' : Parser) : core.result.Result display.PairSequence error.ParseError → Prop
  | .Ok q' => PairSeqOk toks q' ∧ first.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ks ids acc', q'.keys.val = first.value.1 :: ks ∧ q'.values.val = first.value.2 :: ids ∧
        (ids ≠ [] → first.«end».val < q'.«end».val) ∧ CollectsD (viewOf s') ks ids acc' ∧
        IterAns (GP E st src toks) toks.val.length [t0] first.«end».val
          (.ok (.list (t0 :: acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GP E st src toks) toks.val.length [t0] first.«end».val .error
  | .Err (.TooDeep _) => IterNone (GP E st src toks) f [t0] first.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem pair_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos0 : Usize)
    (he : EndsEof toks) (hfD : SeedsFit E seeds pos0.val)
    (hK : SpecG st toks src E (fun src s pos b => pattern.parse_pair_item src s pos b which) y)
    (s : Parser) (first : Hit KvT) (t0 : Spec.PTree Spec.Value)
    (keys0 : alloc.vec.Vec (Option tree.NodeId)) (values0 : alloc.vec.Vec tree.NodeId)
    (hk0 : keys0.val = [first.value.1]) (hv0 : values0.val = [first.value.2])
    (hpe : pos0.val ≤ first.«end».val) (hq : first.«end».val ≤ toks.val.length)
    (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    pattern.repeat_pair_item src s y which ⟨keys0, values0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPostP E st toks src seeds f first t0 s' r ⦄ := by
  unfold pattern.repeat_pair_item
  refine WP.spec_mono (repeat_loop_stepP E which st toks src seeds hr y f pos0
    (fun e he' => pg_alt E which st toks src seeds e y f hf he (SeedsFit.later hfD (by scalar_tac)) hK)
    (toks.val.length - first.«end».val + 1)
    s ⟨keys0, values0, first.«end»⟩ [t0] (by simp only []; scalar_tac) hpe
    (by unfold PairSeqOk; simp only [hk0, hv0]; exact ⟨hq, by simp, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ks, ids, acc', c6, c6', c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c6' c8 c9
    refine ⟨c1, c2, c3, c4, c5, ks, ids, acc', ?_, ?_, c9, c7, ?_⟩
    · rw [c6, hk0]; rfl
    · rw [c6', hv0]; rfl
    · simpa using c8
  | .Err (.InvalidSyntax _), c => exact c
  | .Err (.TooDeep _), c => exact c
  | .Err .TooLarge, c => exact c


theorem gatherP_err {T1 T2 : Type} (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit T1 → Prop} {Q2 : Spec.PTree Spec.Value → Hit T2 → Prop} {L : Prop}
    {e : error.ParseError}
    (h : AgreeG (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) f Q2 L (.Err e)) :
    AgreeG (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n (elemP E)).bind
        (gatherKP E st src toks n rest acc) := funext (fun n => sq_gatherP E st src toks n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [AgreeG] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gatherP_none {T1 T2 : Type} (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit T1 → Prop} {Q2 : Spec.PTree Spec.Value → Hit T2 → Prop} {L : Prop}
    (h : AgreeG (fun n => cx st (specSrc src) (specToks toks) p n (elemP E)) f Q2 L (.Ok none)) :
    AgreeG (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) (elemP E) :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n (elemP E)).bind
        (gatherKP E st src toks n rest acc) := funext (fun n => sq_gatherP E st src toks n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))


end seedbed_python.parser
