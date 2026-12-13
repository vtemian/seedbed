import Proofs.Parser.Expression
import Proofs.Parser.ListContent
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tokThen (k : token.TokenKind) (fN : RuleFn) : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos k
  if b
  then
    let i ← pos + 1#usize
    fN src s i x
  else
    let r ← no_match tree.NodeId
    ok (r, s)

def SepQ (e : Nat) (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, t = .seq [.tok e, .val (.node v)] ∧ Means nodes hit.value v

theorem tok_then_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (k : token.TokenKind) (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hne : k ≠ .EndOfFile)
    (he : EndsEof toks) (hf : f ≤ y.val / 2) (hfit : SeedsFit N seeds (pos.val + 1))
    (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (tokThen k fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k N)) f (SepQ pos.val) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tokThen
  step with at_kind_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    step as ⟨i1, hi1⟩
    step with hT seeds s i1 he (by rw [hi1]; exact hfit) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk hne) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k N)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) N).bind
          (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n k N hk')
    have hA := agree_tail (k := fun tr => .seq [.tok pos.val, tr])
      (Q' := SepQ pos.val (viewOf s1))
      (agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ g6)
        (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
      (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv], hmv⟩)
    rw [← hF] at hA
    exact ⟨g1, g2, g3.shift (by scalar_tac), g4, IfOk.and g5 g7, hA⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt_no st _ _ _ n k N
      (kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))))⟩

section
variable (stp : Nat → Nat → Option (Spec.Res Spec.Value))

def IterAns (len : Nat) (acc : List (Spec.PTree Spec.Value)) (e : Nat) (final : Spec.Res Spec.Value) : Prop :=
  ∃ n₀, ∀ n k, n₀ ≤ n → len - e < k → Spec.iterate (stp n) k e acc = some final

def IterNone (f : Nat) (acc : List (Spec.PTree Spec.Value)) (e : Nat) : Prop :=
  ∀ k, Spec.iterate (stp f) k e acc = none

theorem iterAns_fail {len : Nat} {acc : List (Spec.PTree Spec.Value)} {e : Nat}
    (h : Eventually (fun n => stp n e) .fail) : IterAns stp len acc e (.ok (.list acc) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.iterate, hn n hn', Option.bind_some]

theorem iterAns_noprog {len : Nat} {acc : List (Spec.PTree Spec.Value)} {e q : Nat}
    {t : Spec.PTree Spec.Value} (h : Eventually (fun n => stp n e) (.ok t q)) (hq : ¬ e < q) :
    IterAns stp len acc e (.ok (.list acc) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.iterate, hn n hn', Option.bind_some, hq, ↓reduceIte]

theorem iterAns_error {len : Nat} {acc : List (Spec.PTree Spec.Value)} {e : Nat}
    (h : Eventually (fun n => stp n e) .error) : IterAns stp len acc e .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.iterate, hn n hn', Option.bind_some]

theorem iterAns_next {len : Nat} {acc : List (Spec.PTree Spec.Value)} {final : Spec.Res Spec.Value}
    {e q : Nat} {t : Spec.PTree Spec.Value} (h : Eventually (fun n => stp n e) (.ok t q)) (hq : e < q)
    (hql : q ≤ len) (hl : IterAns stp len (acc ++ [t]) q final) : IterAns stp len acc e final := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hl
  refine ⟨max n₀ m₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.iterate, hn n (by scalar_tac), Option.bind_some, hq, ↓reduceIte]
  exact hm n k' (by scalar_tac) (by scalar_tac)

theorem iterNone_here {f : Nat} {acc : List (Spec.PTree Spec.Value)} {e : Nat} (h : stp f e = none) :
    IterNone stp f acc e := by
  intro k
  cases k with
  | zero => rfl
  | succ k => simp [Spec.iterate, h]

theorem iterNone_next {f : Nat} {acc : List (Spec.PTree Spec.Value)} {e q : Nat} {t : Spec.PTree Spec.Value}
    (hm : Mono (fun n => stp n e)) (h : Eventually (fun n => stp n e) (.ok t q)) (hq : e < q)
    (hl : IterNone stp f (acc ++ [t]) q) : IterNone stp f acc e := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Spec.iterate]
    cases hr : stp f e with
    | none => rfl
    | some r =>
      have hu := eventually_unique hm h f hr
      subst hu
      simp only [Option.bind_some, hq, ↓reduceIte]
      exact hl k

end

inductive Collects (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : Collects vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {e : Nat} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → Collects vw ids acc → Collects vw (id :: ids) (.seq [.tok e, .val (.node v)] :: acc)

theorem Collects.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) (hs : vw.Sub vw') : Collects vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem Collects.append {vw : View} {ids1 ids2 : List tree.NodeId} {acc1 acc2 : List (Spec.PTree Spec.Value)}
    (h1 : Collects vw ids1 acc1) (h2 : Collects vw ids2 acc2) : Collects vw (ids1 ++ ids2) (acc1 ++ acc2) := by
  induction h1 with
  | nil => exact h2
  | cons hm _ ih => exact .cons hm ih

theorem Collects.nil_iff {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) : ids = [] ↔ acc = [] := by
  cases h <;> simp

theorem Collects.mapM {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) :
    ∃ k, ∀ k', k ≤ k' → ids.mapM (meaning vw k') = some (Spec.seconds acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons hm _ ih =>
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun k' hk' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 k' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 k' (by scalar_tac), Spec.seconds]
    rfl

def SolidEnd (toks : alloc.vec.Vec token.Token) (e : Nat) : Prop :=
  0 < e ∧ ∃ h : e - 1 < toks.val.length, Spec.isLayoutKind (toks.val[e - 1]).kind = false

def StepF (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (N : Spec.Rule) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => cx st (specSrc src) (specToks toks) e n (preAlt k N)

def RepPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (k : token.TokenKind) (N : Spec.Rule) (f : Nat) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ (ids ≠ [] → q.«end».val < q'.«end».val) ∧
        Collects (viewOf s') ids acc' ∧
        IterAns (StepF st src toks k N) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepF st src toks k N) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepF st src toks k N) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : Separated) (g : RuleFn) (k : token.TokenKind)
    (N : Spec.Rule) (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, parser.separated_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt k N))
        f (SepQ e.val)) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → SeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      repeat_separated_loop src s y which q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPost st toks src seeds k N f q acc s' r ⦄ := by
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
        exact iterAns_fail (StepF st src toks k N) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, htv, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        subst htv
        have hev' : Eventually (fun n => StepF st src toks k N n q.«end».val) (.ok _ hit.«end».val) := hev
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          step as ⟨items1, hitems1⟩
          step with ih s1 ⟨items1, hit.«end»⟩ (acc ++ [.seq [.tok q.«end».val, .val (.node v)]])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold SeqOk; simp only [hitems1, List.length_append, List.length_singleton]; exact ⟨h2, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, hit.value :: ids,
              .seq [.tok q.«end».val, .val (.node v)] :: acc', ?_, fun _ => by simp only [] at c2; scalar_tac, .cons hmv3 c7, ?_⟩
            · simp only [] at c6
              rw [c6, hitems1]
              simp
            · have e : acc ++ [Spec.PTree.seq [.tok q.«end».val, .val (.node v)]] ++ acc' =
                  acc ++ Spec.PTree.seq [.tok q.«end».val, .val (.node v)] :: acc' := by simp
              rw [e] at c8
              exact iterAns_next _ hev' hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val (preAlt k N)) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepF st src toks k N) hev' (by scalar_tac)

theorem first_item_content (value : tree.NodeId) (e : Usize) :
    first_item value e ⦃ q => q.«end» = e ∧ q.items.val = [value] ⦄ := by
  unfold first_item action.singleton_seq
  step*

theorem repeat_separated_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : Separated) (g : RuleFn) (k : token.TokenKind)
    (N : Spec.Rule) (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, parser.separated_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt k N))
        f (SepQ e.val))
    (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)) (hpe : pos0.val ≤ q.«end».val)
    (hq : SeqOk toks q) (hse : SolidEnd toks q.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    repeat_separated src s y which q ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ RepPost st toks src seeds k N f q acc s' r ⦄ := by
  unfold repeat_separated
  exact repeat_loop_step st toks src seeds hr which g k N y f pos0 hg hI (toks.val.length - q.«end».val + 1)
    s q acc (by scalar_tac) hpe hq hse hgd hml hm hms

def plusK (acc : List (Spec.PTree Spec.Value)) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => some (.ok (.seq (acc ++ [t])) q)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_plus (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (N : Spec.Rule) (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n [.plus (preAlt k N)] acc q =
      ((Spec.iterate (StepF st src toks k N n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusK acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  congr 1
  funext res
  cases res <;> simp [plusK]

theorem plus_fail (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (h : IterAns (StepF st src toks k N) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (preAlt k N)] acc q) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plus_ok (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (a : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepF st src toks k N) toks.val.length [] q (.ok (.list (a :: rest)) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (preAlt k N)] acc q)
      (.ok (.seq (acc ++ [.list (a :: rest)])) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plus_error (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepF st src toks k N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (preAlt k N)] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plus_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepF st src toks k N) f [] q) :
    SQ st (specSrc src) (specToks toks) f [.plus (preAlt k N)] acc q = none := by
  rw [sq_plus, h (toks.val.length + 1)]
  rfl

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem lift_ref (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p q : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) (.ok t q))
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [t]) q) f Q L r) :
    Agree (fun n => SQ st src toks n (.ref N :: rest) acc p) f Q L r := by
  simp only [SQ_ref]
  exact agree_bind (mono_run st src toks p N) hev h

theorem lift_ref_ev (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p q : Nat) (t : Spec.PTree Spec.Value) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) (.ok t q))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [t]) q) x) :
    Eventually (fun n => SQ st src toks n (.ref N :: rest) acc p) x := by
  simp only [SQ_ref]
  exact eventually_bind hev h

end

theorem Collects.mapM_cons {vw : View} {first : tree.NodeId} {a : Spec.Node} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (hf : Means vw first a) (h : Collects vw ids acc) :
    ∃ k, (first :: ids).mapM (meaning vw k) = some (a :: Spec.seconds acc) := by
  obtain ⟨k1, hk1⟩ := hf
  obtain ⟨k2, hk2⟩ := h.mapM
  refine ⟨max k1 k2, ?_⟩
  have h1 := meaning_le_gen (View.Sub.refl _) k1 (max k1 k2) (by scalar_tac) _ _ hk1
  simp only [List.mapM_cons, h1, hk2 (max k1 k2) (by scalar_tac)]
  rfl

end seedbed_python.parser
