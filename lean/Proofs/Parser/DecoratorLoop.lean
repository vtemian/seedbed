import Proofs.Parser.DecoratorStep
import Proofs.Parser.ListLoop
import Proofs.Parser.StarSingle
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def StepD (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) :
    Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => cx st (specSrc src) (specToks toks) e n decItem

inductive CollectsDec (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsDec vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {a b : Nat} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsDec vw ids acc →
      CollectsDec vw (id :: ids) (.seq [.tok a, .val (.node v), .tok b] :: acc)

theorem CollectsDec.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsDec vw ids acc) (hs : vw.Sub vw') : CollectsDec vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsDec.nil_of {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsDec vw ids acc) (ha : acc = []) : ids = [] := by
  cases h with
  | nil => rfl
  | cons _ _ => simp at ha

theorem CollectsDec.meansAll {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsDec vw ids acc) : MeansAll vw ids (Spec.middles acc) := by
  induction h with
  | nil => exact MeansAll.nil _
  | cons hm _ ih =>
    simp only [Spec.middles]
    exact MeansAll.cons hm ih

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem sq_plus_dec (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n [.plus decItem] acc q =
      ((Spec.iterate (StepD st src toks n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusK acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  congr 1
  funext res
  cases res <;> simp [plusK]

theorem plusD_fail (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (h : IterAns (StepD st src toks) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus decItem] acc q) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_dec, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusD_ok (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (a : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepD st src toks) toks.val.length [] q (.ok (.list (a :: rest)) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus decItem] acc q)
      (.ok (.seq (acc ++ [.list (a :: rest)])) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_dec, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusD_error (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepD st src toks) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus decItem] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_dec, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusD_none (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepD st src toks) f [] q) :
    SQ st (specSrc src) (specToks toks) f [.plus decItem] acc q = none := by
  rw [sq_plus_dec, h (toks.val.length + 1)]
  rfl

end

def RepPostDec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (pos0 : Usize) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqL toks pos0 q' ∧ q.«end».val ≤ q'.«end».val ∧
      (q'.«end».val = q.«end».val ∨ NotEof toks q'.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ CollectsDec (viewOf s') ids acc' ∧
        (acc' = [] → q'.«end».val = q.«end».val) ∧ (acc' ≠ [] → q.«end».val < q'.«end».val) ∧
        IterAns (StepD st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepD st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepD st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_decorator_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val < e → SeedsFit .named_expression seeds e)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression y) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqL toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      compound.repeat_decorator_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostDec st toks src seeds f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    unfold compound.repeat_decorator_loop
    step with decorator_step st toks src seeds he y f hf q.«end» (hfitE _ (by scalar_tac)) hN
      s hgd hlt hml hm hms as ⟨r1, s1, a1, a2, dp⟩
    obtain ⟨a3, a4, a5, a6⟩ := dp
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
        refine ⟨a1, a2, hq, Nat.le_refl _, Or.inl rfl, a5.1, a5.2, [], [], by simp, .nil, fun _ => rfl,
          fun h => absurd rfl h, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepD st src toks) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, htv, hmv, hlt'⟩ := a6
        have hev' : Eventually (fun n => StepD st src toks n q.«end».val) (.ok t hit.«end».val) := hev
        obtain ⟨h1', h2', h3'⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        have hgt : hit.«end» > q.«end» := by scalar_tac
        simp only [hgt, ↓reduceIte]
        have hneof := notEof_lt he a4
        step with singleton_seq_content hit.value as ⟨vv, hvv⟩
        have hcap : q.items.val.length + (alloc.vec.Vec.deref vv).length ≤ Usize.max := by
          simp only [vec_deref_length, hvv]
          simp only [List.length_singleton]
          scalar_tac
        step with seq_extend_content q.items (alloc.vec.Vec.deref vv) hcap as ⟨v1, hv1⟩
        have hv1' : v1.val = q.items.val ++ [hit.value] := by
          simpa [alloc.vec.Vec.deref, hvv] using hv1
        step with ih s1 ⟨v1, hit.«end»⟩ (acc ++ [t])
          (by simp only []; scalar_tac) (by simp only []; scalar_tac) hneof
          (by
            refine ⟨?_, h2'⟩
            simp only [hv1', List.length_append, List.length_singleton]
            scalar_tac)
          a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
        refine ⟨f1, a2.trans f2, ?_⟩
        have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
        subst htv
        match r3, f3 with
        | .Ok q3, ⟨c1, c2, c3, c4, c5, ids2, acc2, c6, c7, c8, c9, c10⟩ =>
          simp only [] at c1 c2 c3 c6 c8 c9 c10
          refine ⟨c1, by scalar_tac, Or.inr ?_, c4, c5, hit.value :: ids2,
            .seq [.tok q.«end».val, .val (.node v), .tok (hit.«end».val - 1)] :: acc2, ?_,
            .cons hmv3 c7, fun h => by simp at h, fun _ => by scalar_tac, ?_⟩
          · rcases c3 with h | h
            · rw [h]; exact a4
            · exact h
          · rw [c6, hv1']
            simp
          · have e' : acc ++ [Spec.PTree.seq [.tok q.«end».val, .val (.node v), .tok (hit.«end».val - 1)]] ++ acc2 =
                acc ++ Spec.PTree.seq [.tok q.«end».val, .val (.node v), .tok (hit.«end».val - 1)] :: acc2 := by simp
            rw [e'] at c10
            exact iterAns_next _ hev' hlt' (by scalar_tac) c10
        | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hlt' (by scalar_tac) c
        | .Err (.TooDeep _), c =>
          exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val decItem) hev' hlt' c
        | .Err .TooLarge, c => exact c

end seedbed_python.parser
