import Proofs.CheckStream
import Proofs.ConstantName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open Spec.Check (FieldState fieldsBad fieldStep thirdField debugDelimiter)

def fieldView (s : check.Fields) : FieldState :=
  ⟨(s.saved.val.take s.level.val).reverse.map (fun x => x.val), s.braces.val, s.pending⟩

def FieldBound (i : Nat) (s : check.Fields) : Prop :=
  s.level.val ≤ s.saved.val.length ∧ s.saved.val.length ≤ i ∧ s.braces.val ≤ i

def FieldPost (i : Nat) (want : Option FieldState) :
    core.result.Result check.Fields error.ParseError → Prop
  | .Ok s => want = some (fieldView s) ∧ FieldBound (i + 1) s
  | .Err e => want = none ∧ ∃ o, e = .InvalidSyntax o

theorem is_debug_end_eq (k : token.TokenKind) :
    check.is_debug_end k = ok (debugDelimiter k) := by
  cases k <;> simp [check.is_debug_end, debugDelimiter, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
    token.TokenKind.read_discriminant]

theorem field_kind_eq (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Name = ok (decide (k = .Name)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .FstringStart = ok (decide (k = .FstringStart)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .TstringStart = ok (decide (k = .TstringStart)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .FstringEnd = ok (decide (k = .FstringEnd)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .TstringEnd = ok (decide (k = .TstringEnd)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Lbrace = ok (decide (k = .Lbrace)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Rbrace = ok (decide (k = .Rbrace)) ∧
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Equal = ok (decide (k = .Equal)) := by
  cases k <;> simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
    token.TokenKind.read_discriminant]

theorem field_or {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p then x else if q then x else y) = if p ∨ q then x else y := by
  by_cases h : p <;> simp [h]

theorem field_count_eq (a b : Usize) (n : Nat) (h : 3 ≤ n) (hb : b.val = n - 3) :
    (n == a.val + 3) = decide (a = b) := by
  have he : a = b ↔ n = a.val + 3 := by
    constructor
    · intro eq
      rw [eq]
      scalar_tac
    · intro eq
      apply UScalar.eq_of_val_eq
      scalar_tac
  simp [beq_eq_decide, he]

theorem field_stack (s : check.Fields) (k : Nat) (h : s.level.val = k + 1)
    (hk : k < s.saved.val.length) :
    (fieldView s).bases = s.saved.val[k].val :: ((s.saved.val.take k).reverse.map (fun x => x.val)) := by
  dsimp only [fieldView]
  rw [h, take_succ_getElem _ _ hk]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons]

theorem field_active (source : Slice U8) (t : token.Token) (s : check.Fields) (i : Nat)
    (hs : FieldBound i s) (hi : i < Usize.max) (hp : s.pending = false)
    (ht : check.is_significant t.kind = ok true) :
    check.field_step source t s ⦃ r => FieldPost i
      (fieldStep (parser.specSrc source) (fieldView s) (parser.specTok t)) r ⦄ := by
  obtain ⟨hl, hv, hb⟩ := hs
  have hclear : (fieldView s).pending = false := hp
  have same : FieldPost i (some { fieldView s with pending := false }) (.Ok s) := by
    rw [← hclear]
    exact ⟨rfl, hl, by scalar_tac, by scalar_tac⟩
  obtain ⟨n, fs, ts, fe, te, lb, rb, eq⟩ := field_kind_eq t.kind
  unfold parser.specTok
  simp only [check.field_step, fieldStep, ht, hp, hclear, bind_ok,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte, n, fs, ts, fe, te, lb, rb, eq,
    decide_eq_true_eq, field_or]
  split
  · step with lexer.name.constant_name_eq source t.range.start t.range.«end» as ⟨bad, hbad⟩
    rw [← hbad]
    split
    · step with refuse_eq as ⟨e, he⟩
      exact ⟨rfl, _, he⟩
    · rw [WP.spec_ok]
      exact same
  split
  · split
    next hlt =>
      have hlt' : s.level.val < s.saved.val.length := by scalar_tac
      step as ⟨pair, _, hback⟩
      obtain ⟨_, back⟩ := pair
      dsimp only at hback ⊢
      subst hback
      step as ⟨j, hj⟩
      simp only [FieldPost, FieldBound, fieldView, alloc.vec.Vec.set_val_eq, List.length_set]
      rw [hj, take_set_succ _ _ _ hlt']
      simp
      scalar_tac
    next hge =>
      have he : s.level.val = s.saved.val.length := by scalar_tac
      step as ⟨v, h⟩
      step as ⟨j, hj⟩
      simp only [FieldPost, FieldBound, fieldView, hj, h, hp, he, List.take_length]
      rw [List.take_of_length_le (l := s.saved.val ++ [s.braces]) (by simp)]
      simp
      scalar_tac
  split
  · split
    next hpos =>
      step as ⟨j, hj⟩
      have he : s.level.val = j.val + 1 := by scalar_tac
      clear hj
      refine ⟨?_, by dsimp [FieldBound]; scalar_tac⟩
      rw [field_stack s j.val he (by scalar_tac)]
      simp [fieldView, hp]
    next hzero =>
      have he : s.level.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, hl, by scalar_tac, by scalar_tac⟩
      simp [fieldView, hp, he]
  split
  · step as ⟨j, hj⟩
    refine ⟨?_, by dsimp [FieldBound]; scalar_tac⟩
    simp [fieldView, hp, hj]
  split
  · split
    · step as ⟨j, hj⟩
      refine ⟨?_, by dsimp [FieldBound]; scalar_tac⟩
      simp [fieldView, hp, hj]
    · have he : s.braces.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, hl, by scalar_tac, by scalar_tac⟩
      simp [fieldView, hp, he]
  split
  next heq =>
    simp only [heq, beq_self_eq_true, Bool.true_and]
    split
    · split
      · step as ⟨j, hj⟩
        have he : s.level.val = j.val + 1 := by scalar_tac
        clear hj
        step as ⟨base, hbase⟩
        step as ⟨prior, hprior⟩
        have ht : thirdField (fieldView s) = decide (base = prior) := by
          unfold thirdField
          rw [field_stack s j.val he (by scalar_tac)]
          simpa only [hbase, fieldView] using field_count_eq base prior s.braces.val (by scalar_tac) hprior
        rw [ht]
        exact ⟨rfl, hl, by scalar_tac, by scalar_tac⟩
      · have ht : thirdField (fieldView s) = false := by
          unfold thirdField
          split
          · rfl
          · simp only [fieldView, beq_eq_decide, decide_eq_false_iff_not]
            scalar_tac
        rw [ht, WP.spec_ok]
        exact same
    · have he : s.level.val = 0 := by scalar_tac
      have ht : thirdField (fieldView s) = false := by simp [fieldView, he, thirdField]
      rw [ht, WP.spec_ok]
      exact same
  next heq =>
    simpa only [beq_eq_decide, heq, decide_false, Bool.false_and, WP.spec_ok] using same

theorem field_step_eq (source : Slice U8) (t : token.Token) (s : check.Fields) (i : Nat)
    (hs : FieldBound i s) (hi : i < Usize.max) :
    check.field_step source t s ⦃ r => FieldPost i
      (if Spec.isSignificant (parser.specTok t) then
        fieldStep (parser.specSrc source) (fieldView s) (parser.specTok t)
       else some (fieldView s)) r ⦄ := by
  obtain ⟨b, hb, hsig⟩ := stream_inputs (is_significant_eq t.kind)
  have h : b = Spec.isSignificant (parser.specTok t) := hsig
  rw [← h]
  cases b
  · simp only [check.field_step, hb, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, hs.1, Nat.le_succ_of_le hs.2.1, Nat.le_succ_of_le hs.2.2⟩
  · have reset : check.field_step source t s =
        if s.pending && debugDelimiter t.kind then ok (.Err (.InvalidSyntax t.range.start))
        else check.field_step source t { s with pending := false } := by
      obtain ⟨saved, level, braces, pending⟩ := s
      cases pending <;>
        simp only [check.field_step, hb, bind_ok, is_debug_end_eq, check.refuse,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [reset]
    split
    next bad =>
      simp only [WP.spec_ok, FieldPost, ↓reduceIte, fieldStep, fieldView, parser.specTok, bad]
      exact ⟨trivial, _, rfl⟩
    next good =>
      have hr := field_active source t { s with pending := false } i hs hi rfl hb
      simpa only [fieldStep, fieldView, thirdField, parser.specTok, good, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] using hr

theorem fields_loop_aux (source : Slice U8) (tokens : Slice token.Token) (n : Nat) :
    ∀ (index : Usize) (s : check.Fields), tokens.length - index.val = n →
    index.val ≤ tokens.length → FieldBound index.val s →
    check.check_fields_loop source tokens s index ⦃ r =>
      CheckResult (fieldsBad (parser.specSrc source) (fieldView s) (sigDrop tokens index.val) = true) r ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index s hn hi hs
  unfold check.check_fields_loop
  dsimp only
  split
  next hlt =>
    step as ⟨t, ht⟩
    step with field_step_eq source t s index.val hs (by scalar_tac) as ⟨r, hr⟩
    have hd := sigDrop_cons tokens index.val t (by scalar_tac) (by rw [ht])
    cases r with
    | Ok s' =>
      obtain ⟨he, hb⟩ := hr
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨j, hj⟩
      step with ih _ (by scalar_tac) j s' rfl (by scalar_tac) (by rwa [hj]) as ⟨r, h⟩
      rw [hd]
      rw [hj] at h
      split
      next hsig =>
        rw [ite_eq_left hsig] at he
        simpa only [List.singleton_append, fieldsBad, he] using h
      next hsig =>
        rw [ite_eq_right hsig, Option.some.injEq] at he
        rw [List.nil_append, he]
        exact h
    | Err e =>
      obtain ⟨he, herr⟩ := hr
      step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r, hr'⟩
      subst hr'
      apply CheckResult.err _ e herr
      rw [hd]
      split
      next hsig =>
        rw [ite_eq_left hsig] at he
        simp only [List.singleton_append, fieldsBad, he]
      next hsig => simp [hsig] at he
  next hge =>
    rw [sigDrop_end tokens index.val (by scalar_tac)]
    simp only [WP.spec_ok]
    exact CheckResult.ok (fun h => Bool.false_ne_true h)

theorem check_fields_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_fields source tokens ⦃ r =>
      CheckResult (Spec.invalidField (parser.specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_fields
  step with fields_loop_aux source tokens _ 0#usize ⟨alloc.vec.Vec.new Usize, 0#usize, 0#usize, false⟩
    rfl (by scalar_tac) (by simp [FieldBound]) as ⟨r, hr⟩
  rw [sigDrop_zero] at hr
  exact hr

end seedbed_python.checkpass
