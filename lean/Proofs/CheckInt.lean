import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def digitOrUnderscore (b : Nat) : Bool := Spec.Check.isDigit b || b == 95

def nonzeroDigit (b : Nat) : Bool := Spec.Check.isDigit b && b != 48

def intTok (src : List Nat) (t : Spec.Tok) : Bool :=
  let bs := Spec.Check.bytesIn src t.start t.stop
  t.kind == .Number && Spec.Check.byteAt src t.start != 48 && bs.all digitOrUnderscore &&
    decide (4300 < (bs.filter Spec.Check.isDigit).length) && bs.any nonzeroDigit

theorem intAt_eq (src : List Nat) (L : List Spec.Tok) (i : Nat) :
    Spec.Check.intAt src L i = (L[i]?.map (intTok src)).getD false := by
  unfold Spec.Check.intAt intTok digitOrUnderscore nonzeroDigit
  cases L[i]? <;> simp

theorem intTooLong_iff (src : List Nat) (L : List Spec.Tok) :
    Spec.intTooLong src L ↔ L.any (intTok src) = true := by
  unfold Spec.intTooLong
  simp only [intAt_eq, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨L[i], List.getElem_mem hi, ?_⟩
    simpa [List.getElem?_eq_getElem hi] using h
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using h⟩

theorem intTok_significant (src : List Nat) (t : Spec.Tok) (h : intTok src t = true) :
    Spec.isSignificant t = true := by
  unfold intTok at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, _⟩, _⟩, _⟩, _⟩ := h
  simp [Spec.isSignificant, hk]

theorem any_filter_sig (src : List Nat) (L : List Spec.Tok) :
    (L.filter Spec.isSignificant).any (intTok src) = L.any (intTok src) := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    rw [List.filter_cons]
    by_cases hs : Spec.isSignificant x = true
    · simp [hs, ih]
    · have : intTok src x = false := by
        by_contra hc
        exact hs (intTok_significant src x (by simpa using hc))
      simp [hs, this, ih]


theorem is_digit_eq (b : U8) :
    check.is_digit b ⦃ r => r = Spec.Check.isDigit b.val ⦄ := by
  unfold check.is_digit Spec.Check.isDigit
  split
  next h1 =>
    have h1' : 48 ≤ b.val := by scalar_tac
    split
    next h2 =>
      have h2' : b.val ≤ 57 := by scalar_tac
      simp [h1', h2']
    next h2 =>
      have h2' : ¬ b.val ≤ 57 := by scalar_tac
      simp [h2']
  next h1 =>
    have h1' : ¬ 48 ≤ b.val := by scalar_tac
    simp [h1']

theorem nz_eq (nonzero : Bool) (byte : U8) :
    (if nonzero = true then ok true else ok (byte != 48#u8)) =
      ok (nonzero || byte.val != 48) := by
  cases nonzero
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    by_cases h : byte = 48#u8
    · have h' : byte.val = 48 := by rw [h]; rfl
      simp [h]
    · have h' : byte.val ≠ 48 := fun e => h (by rw [u8_eq_iff]; simpa using e)
      have a : (byte != 48#u8) = true := by simpa using h
      have b : (byte.val != 48) = true := by simpa using h'
      rw [a, b]
  · simp

theorem scan_digits_aux (source : Slice U8) (e : Usize) (n : Nat) :
    ∀ (pos count : Usize) (nonzero : Bool), e.val - pos.val = n →
    count.val + (e.val - pos.val) ≤ Usize.max →
    check.scan_digits_loop source e pos count nonzero ⦃ r =>
      ((Spec.Check.bytesIn (parser.specSrc source) pos.val e.val).all digitOrUnderscore = true →
        ∃ c, r = check.Digits.Decimal c
            (nonzero || (Spec.Check.bytesIn (parser.specSrc source) pos.val e.val).any nonzeroDigit) ∧
          c.val = count.val +
            ((Spec.Check.bytesIn (parser.specSrc source) pos.val e.val).filter Spec.Check.isDigit).length) ∧
      ((Spec.Check.bytesIn (parser.specSrc source) pos.val e.val).all digitOrUnderscore = false →
        r = check.Digits.NotDecimal) ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pos count nonzero hn hc
  unfold check.scan_digits_loop
  split
  next hlt =>
    step with byte_at_eq source pos as ⟨byte, hbyte⟩
    step with is_digit_eq as ⟨b, hb⟩
    rw [bytesIn_cons _ _ _ (by scalar_tac), List.all_cons, List.any_cons, List.filter_cons, ← hbyte]
    split
    next hd =>
      have hdig : Spec.Check.isDigit byte.val = true := by rw [← hb]; exact hd
      rw [nz_eq]
      step as ⟨count1, hcount1⟩
      step as ⟨pos1, hpos1⟩
      step with ih _ (by scalar_tac) pos1 count1 (nonzero || byte.val != 48) rfl (by scalar_tac) as ⟨r, h1, h2⟩
      rw [hpos1] at h1 h2
      simp only [digitOrUnderscore, hdig, Bool.true_or, Bool.true_and, nonzeroDigit, ite_true]
      refine ⟨fun h => ?_, fun h => h2 h⟩
      obtain ⟨c, hr, hcv⟩ := h1 h
      refine ⟨c, ?_, ?_⟩
      · rw [hr]
        congr 1
        simp [Bool.or_assoc]
      · rw [hcv, hcount1]
        simp
        scalar_tac
    next hd =>
      have hdig : Spec.Check.isDigit byte.val = false := by rw [← hb]; simpa using hd
      split
      next hu =>
        have hu' : byte.val ≠ 95 := by
          intro e
          have : byte = 95#u8 := by rw [u8_eq_iff]; simpa using e
          simp [this] at hu
        simp [digitOrUnderscore, hdig, hu', beq_eq_decide]
      next hu =>
        have hu' : byte.val = 95 := by
          simpa using hu
        step as ⟨pos1, hpos1⟩
        step with ih _ (by scalar_tac) pos1 count nonzero rfl (by scalar_tac) as ⟨r, h1, h2⟩
        rw [hpos1] at h1 h2
        simp only [digitOrUnderscore, hu', beq_self_eq_true, nonzeroDigit]
        exact ⟨h1, h2⟩
  next hge =>
    rw [bytesIn_of_le _ _ _ (by scalar_tac)]
    simp


theorem max_int_digits : check.MAX_INT_DIGITS.val = 4300 := by
  simp [check.MAX_INT_DIGITS]

theorem kind_ne_Number (k : token.TokenKind) :
    core.cmp.PartialEq.ne.trait_default token.TokenKind.Insts.CoreCmpPartialEqTokenKind k
      token.TokenKind.Number ⦃ r => r = decide (k ≠ token.TokenKind.Number) ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default
  cases k <;>
    simp [core.cmp.PartialEq.ne.default, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      token.TokenKind.read_discriminant]

theorem int_digits_step_eq (source : Slice U8) (tok : token.Token) :
    check.int_digits_step source tok ⦃ r =>
      CheckResult (intTok (parser.specSrc source) (parser.specTok tok) = true) r ⦄ := by
  unfold check.int_digits_step
  step with kind_ne_Number as ⟨b, hb⟩
  split
  next hk =>
    simp only [WP.spec_ok]
    apply CheckResult.ok
    have : tok.kind ≠ token.TokenKind.Number := by
      rw [hb] at hk; simpa using hk
    simp [intTok, parser.specTok, this]
  next hk =>
    have hk' : tok.kind = token.TokenKind.Number := by
      rw [hb] at hk; simpa using hk
    have hl : 0 + (tok.range.«end».val - tok.range.start.val) ≤ Usize.max := by scalar_tac
    split
    step as ⟨len, hlen⟩
    split
    · simp only [WP.spec_ok]
      apply CheckResult.ok
      have hlen' : tok.range.«end».val - tok.range.start.val ≤ 4300 := by
        have := max_int_digits
        scalar_tac
      have bound : ¬ 4300 <
          ((Spec.Check.bytesIn (parser.specSrc source) tok.range.start.val tok.range.«end».val).filter
            Spec.Check.isDigit).length := by
        apply Nat.not_lt_of_ge
        refine Nat.le_trans (List.length_filter_le _ _) ?_
        rw [Spec.Check.bytesIn, List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) hlen'
      simp [intTok, parser.specTok, bound]
    all_goals
      step with byte_at_eq source tok.range.start as ⟨first, hfirst⟩
      split
      next hz =>
        simp only [WP.spec_ok]
        apply CheckResult.ok
        have hzero : Spec.Check.byteAt (parser.specSrc source) tok.range.start.val = 48 := by
          rw [u8_eq_iff] at hz
          simpa [hfirst] using hz
        simp [intTok, parser.specTok, hzero]
      rename_i hz
      have hnonzero : Spec.Check.byteAt (parser.specSrc source) tok.range.start.val ≠ 48 := by
        rw [← hfirst]
        exact fun e => hz (by rw [u8_eq_iff]; simpa using e)
      unfold check.scan_digits
      step with scan_digits_aux source tok.range.«end» _ tok.range.start 0#usize false rfl
        (by scalar_tac) as ⟨d, h1, h2⟩
      cases hall : (Spec.Check.bytesIn (parser.specSrc source) tok.range.start.val tok.range.«end».val).all
        digitOrUnderscore
      · rw [h2 hall]
        simp only [WP.spec_ok]
        apply CheckResult.ok
        simp [intTok, parser.specTok, hall]
      · obtain ⟨c, hd, hc⟩ := h1 hall
        subst hd
        dsimp only
        split
        next hcount =>
          split
          next hnz =>
            step with refuse_eq as ⟨pe, hpe⟩
            apply CheckResult.err
            · have hm := max_int_digits
              have hc' : 4300 < c.val := by scalar_tac
              rw [hc, Nat.zero_add] at hc'
              have hnz' : (Spec.Check.bytesIn (parser.specSrc source) tok.range.start.val
                  tok.range.«end».val).any nonzeroDigit = true := by simpa using hnz
              simp [intTok, parser.specTok, hk', hnonzero, hall, hc', hnz']
            · exact ⟨_, by rw [hpe]⟩
          next hnz =>
            simp only [WP.spec_ok]
            apply CheckResult.ok
            simp_all [intTok, parser.specTok]
        next hcount =>
          simp only [WP.spec_ok]
          apply CheckResult.ok
          have hc' : ¬ 4300 < c.val := by
            rw [max_int_digits.symm]; scalar_tac
          simp_all [intTok, parser.specTok]


theorem int_loop_aux (source : Slice U8) (tokens : Slice token.Token) (n : Nat) :
    ∀ (index : Usize), tokens.length - index.val = n → index.val ≤ tokens.length →
    check.check_int_digits_loop source tokens index ⦃ r =>
      CheckResult (((tokens.val.drop index.val).map parser.specTok).any
        (intTok (parser.specSrc source)) = true) r ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index hn hi
  unfold check.check_int_digits_loop
  dsimp only
  split
  next hlt =>
    step as ⟨t, ht⟩
    step with int_digits_step_eq source t as ⟨r, hr⟩
    have hlt' : index.val < tokens.val.length := by scalar_tac
    have hd : (tokens.val.drop index.val).map parser.specTok =
        parser.specTok t :: (tokens.val.drop (index.val + 1)).map parser.specTok := by
      rw [List.drop_eq_getElem_cons hlt', ← ht]
      rfl
    rcases r with u | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨index1, hindex1⟩
      step with ih _ (by scalar_tac) index1 rfl (by scalar_tac) as ⟨r, hr2⟩
      rw [hd, List.any_cons]
      have hf : intTok (parser.specSrc source) (parser.specTok t) = false := by
        by_contra hc
        exact (hr.1.mp rfl) (by simpa using hc)
      simp only [hf, Bool.false_or]
      rw [hindex1] at hr2
      exact hr2
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r, hr3⟩
      subst hr3
      have hf : intTok (parser.specSrc source) (parser.specTok t) = true := by
        by_contra hc
        have : core.result.Result.Err e = core.result.Result.Ok () :=
          hr.1.mpr (by simpa using hc)
        cases this
      apply CheckResult.err
      · rw [hd]
        simp [hf]
      · exact hr.2 e rfl
  next hge =>
    have : tokens.val.length ≤ index.val := by scalar_tac
    simp only [WP.spec_ok, List.drop_eq_nil_of_le this, List.map_nil, List.any_nil]
    exact CheckResult.ok (fun h => Bool.false_ne_true h)


theorem check_int_digits_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_int_digits source tokens ⦃ r =>
      CheckResult (Spec.intTooLong (parser.specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_int_digits
  step with int_loop_aux source tokens _ 0#usize rfl (by scalar_tac) as ⟨r, hr⟩
  refine hr.congr ?_
  rw [intTooLong_iff]
  unfold sigToks
  rw [any_filter_sig]
  simp

end seedbed_python.checkpass
