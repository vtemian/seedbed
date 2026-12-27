import Proofs.CheckStream
import Proofs.ConstantName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open Spec.Check (FieldState fieldsBad fieldStep thirdField debugDelimiter)

def fieldView (s : check.Fields) : FieldState :=
  let saved := (s.saved.val.take s.level.val).reverse.map (fun x => x.val)
  ⟨if s.active then s.base.val :: saved else [], s.braces.val, s.pending⟩

def FieldBound (i : Nat) (s : check.Fields) : Prop :=
  s.level.val ≤ s.saved.val.length ∧ s.saved.val.length ≤ i ∧ s.braces.val ≤ i ∧
    (s.active = false → s.level.val = 0)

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

theorem field_stack (s : check.Fields) (k : Nat) (ha : s.active = true) (h : s.level.val = k + 1)
    (hk : k < s.saved.val.length) :
    (fieldView s).bases.tail = s.saved.val[k].val :: ((s.saved.val.take k).reverse.map (fun x => x.val)) := by
  simp only [fieldView, ha, ↓reduceIte, List.tail_cons]
  rw [h, take_succ_getElem _ _ hk]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons]

theorem field_active (source : Slice U8) (t : token.Token) (s : check.Fields) (i : Nat)
    (hs : FieldBound i s) (hi : i < Usize.max) (hp : s.pending = false)
    (ht : check.is_significant t.kind = ok true) :
    check.field_step source t s ⦃ r => FieldPost i
      (fieldStep (parser.specSrc source) (fieldView s) (parser.specTok t)) r ⦄ := by
  obtain ⟨hl, hv, hb, inactive⟩ := hs
  have hclear : (fieldView s).pending = false := hp
  have same : FieldPost i (some { fieldView s with pending := false }) (.Ok s) := by
    rw [← hclear]
    exact ⟨rfl, hl, by scalar_tac, by scalar_tac, inactive⟩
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
  · cases ha : s.active
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨?_, hl, by scalar_tac, by scalar_tac, by simp⟩
      simp [fieldView, hp, ha, inactive ha]
    · simp only [↓reduceIte]
      split
      next hlt =>
        have hlt' : s.level.val < s.saved.val.length := by scalar_tac
        step as ⟨pair, _, hback⟩
        obtain ⟨_, back⟩ := pair
        dsimp only at hback ⊢
        subst hback
        step as ⟨j, hj⟩
        simp only [FieldPost, FieldBound, fieldView, ha, alloc.vec.Vec.set_val_eq, List.length_set]
        rw [hj, take_set_succ _ _ _ hlt']
        simp
        scalar_tac
      next hge =>
        have he : s.level.val = s.saved.val.length := by scalar_tac
        step as ⟨v, h⟩
        step as ⟨j, hj⟩
        simp only [FieldPost, FieldBound, fieldView, ha, hj, h, hp, he, List.take_length]
        rw [List.take_of_length_le (l := s.saved.val ++ [s.base]) (by simp)]
        simp
        scalar_tac
  split
  · split
    next hpos =>
      have ha : s.active = true := by
        cases h : s.active
        · have hz := inactive h
          scalar_tac
        · rfl
      step as ⟨j, hj⟩
      have he : s.level.val = j.val + 1 := by scalar_tac
      clear hj
      step as ⟨base, hbase⟩
      refine ⟨?_, by scalar_tac, by scalar_tac, by scalar_tac, by simp [ha]⟩
      rw [field_stack s j.val ha he (by scalar_tac)]
      simp [fieldView, hp, ha, hbase]
    next hzero =>
      have he : s.level.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, hl, by scalar_tac, by scalar_tac, fun _ => he⟩
      cases ha : s.active <;> simp [fieldView, hp, ha, he]
  split
  · step as ⟨j, hj⟩
    refine ⟨?_, hl, by scalar_tac, by scalar_tac, inactive⟩
    simp [fieldView, hp, hj]
  split
  · split
    · step as ⟨j, hj⟩
      refine ⟨?_, hl, by scalar_tac, by scalar_tac, inactive⟩
      simp [fieldView, hp, hj]
    · have he : s.braces.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, hl, by scalar_tac, by scalar_tac, inactive⟩
      simp [fieldView, hp, he]
  split
  next heq =>
    simp only [heq, beq_self_eq_true, Bool.true_and]
    cases ha : s.active
    · have ht : thirdField (fieldView s) = false := by simp [fieldView, ha, thirdField]
      simpa only [ht, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] using same
    · simp only [↓reduceIte]
      split
      · step as ⟨prior, hprior⟩
        have ht : thirdField (fieldView s) = decide (s.base = prior) := by
          simpa only [fieldView, ha, ↓reduceIte, thirdField] using
            field_count_eq s.base prior s.braces.val (by scalar_tac) hprior
        rw [ht]
        exact ⟨by simp [fieldView, ha], hl, by scalar_tac, by scalar_tac, by simp⟩
      · have ht : thirdField (fieldView s) = false := by
          simp only [fieldView, ha, ↓reduceIte, thirdField, beq_eq_decide, decide_eq_false_iff_not]
          scalar_tac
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
    exact ⟨rfl, hs.1, Nat.le_succ_of_le hs.2.1, Nat.le_succ_of_le hs.2.2.1, hs.2.2.2⟩
  · have reset : check.field_step source t s =
        if s.pending && debugDelimiter t.kind then ok (.Err (.InvalidSyntax t.range.start))
        else check.field_step source t { s with pending := false } := by
      obtain ⟨saved, level, braces, base, active, pending⟩ := s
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
      unfold parser.specTok at hr ⊢
      cases ha : s.active <;>
        simpa only [fieldStep, fieldView, thirdField, ha, good, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] using hr

theorem constant_name_skip (src : List Nat) (start stop : Nat) (first : U8)
    (hf : first.val = src.getD start 0) (small : first.val < 128)
    (hn : first.val ≠ 78) (ht : first.val ≠ 84) (hf' : first.val ≠ 70) :
    Spec.constantName src start stop = false := by
  have skip (k : Nat) (ks : List Nat) (ne : first.val ≠ k) :
      Spec.constantWord src start stop (k :: ks) = false := by
    simp only [Spec.constantWord, Spec.constantTail, Spec.constantLetter, ← hf, small, ↓reduceIte,
      beq_eq_decide, ne, decide_false, Bool.false_and, Bool.and_false]
  simp only [Spec.constantName, skip _ _ hn, skip _ _ ht, skip _ _ hf', Bool.false_or]

def fieldControl : token.TokenKind → Bool
  | .Lbrace | .Rbrace | .FstringStart | .TstringStart | .FstringEnd | .TstringEnd | .Equal => true
  | _ => false

def fieldName : token.TokenKind → Bool
  | .Name => true
  | _ => false

def fieldFlag (pending candidate : Bool) (k : token.TokenKind) : Bool :=
  pending || fieldControl k || (fieldName k && candidate)

theorem field_bind {A B : Type} {op : Result A} {k : A → Result B} {b : B}
    (a : A) (h : op = ok a) (rest : k a = ok b) : (do let x ← op; k x) = ok b := by
  rw [h, bind_ok]
  exact rest

theorem needs_field_flag (source : Slice U8) (t : token.Token) (pending : Bool) (first : U8)
    (h : check.byte_at source t.range.start = ok first) :
    check.needs_field source t pending = ok (fieldFlag pending
      ((((first ≥ 128#u8) || (first = 78#u8)) || (first = 84#u8)) || (first = 70#u8)) t.kind) := by
  unfold check.needs_field
  rw [h, bind_ok]
  refine field_bind (t.kind, fieldControl t.kind) ?_ ?_
  · cases t.kind <;> rfl
  refine field_bind (fieldName t.kind) ?_ ?_
  · cases t.kind <;> rfl
  rfl

theorem field_flag_skip (src : List Nat) (t : Spec.Tok) (s : FieldState) (candidate : Bool)
    (hc : candidate = false → Spec.constantName src t.start t.stop = false)
    (h : fieldFlag s.pending candidate t.kind = false) : fieldStep src s t = some s := by
  obtain ⟨k, start, stop⟩ := t
  obtain ⟨bases, braces, pending⟩ := s
  cases k <;> simp [fieldFlag, fieldControl, fieldName] at h
  all_goals try (rw [h]; rfl)
  simp [fieldStep, h.1, hc h.2]

theorem needs_field_eq (source : Slice U8) (t : token.Token) (s : check.Fields) :
    check.needs_field source t s.pending ⦃ hot => hot = false →
      fieldStep (parser.specSrc source) (fieldView s) (parser.specTok t) = some (fieldView s) ⦄ := by
  obtain ⟨first, h, hf⟩ := stream_inputs (byte_at_eq source t.range.start)
  rw [needs_field_flag source t s.pending first h, WP.spec_ok]
  intro off
  refine field_flag_skip _ _ _ _ ?_ off
  intro hc
  simp at hc
  exact constant_name_skip _ _ _ first hf (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)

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
    have hd := sigDrop_cons tokens index.val t (by scalar_tac) (by rw [ht])
    step with needs_field_eq source t s as ⟨hot, skip⟩
    cases hot
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, hj⟩
      have hb : FieldBound j.val s := by
        rw [hj]
        exact ⟨hs.1, Nat.le_succ_of_le hs.2.1, Nat.le_succ_of_le hs.2.2.1, hs.2.2.2⟩
      step with ih _ (by scalar_tac) j s rfl (by scalar_tac) hb as ⟨r, h⟩
      rw [hd]
      rw [hj] at h
      split
      · simpa only [List.singleton_append, fieldsBad, skip rfl] using h
      · exact h
    simp only [↓reduceIte]
    step with field_step_eq source t s index.val hs (by scalar_tac) as ⟨r, hr⟩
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
  step with fields_loop_aux source tokens _ 0#usize
    ⟨alloc.vec.Vec.new Usize, 0#usize, 0#usize, 0#usize, false, false⟩
    rfl (by scalar_tac) (by simp [FieldBound]) as ⟨r, hr⟩
  rw [sigDrop_zero] at hr
  exact hr

end seedbed_python.checkpass
