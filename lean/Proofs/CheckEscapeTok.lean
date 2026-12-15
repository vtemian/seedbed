import Proofs.CheckEscapeNest
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

@[step]
theorem kind_eq_FstringMiddle (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.FstringMiddle ⦃ r => r = decide (k = token.TokenKind.FstringMiddle) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_TstringMiddle (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.TstringMiddle ⦃ r => r = decide (k = token.TokenKind.TstringMiddle) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

def tokBad (src : List Nat) (st : List Bool) (t : Spec.Tok) : Bool :=
  if t.kind == .String then Spec.Check.stringBad src t
  else if t.kind == .FstringMiddle || t.kind == .TstringMiddle then
    !(st.headD false) && Spec.Check.escapesBad src t.start t.stop false
  else false

def escBad (src : List Nat) (st : List Bool) : List Spec.Tok → Bool
  | [] => false
  | t :: r => tokBad src st t || escBad src (Spec.Check.stackStep src st t) r

def escAtFrom (src : List Nat) (st : List Bool) (toks : List Spec.Tok) (i : Nat) : Bool :=
  match toks[i]? with
  | none => false
  | some t =>
    if t.kind == .String then Spec.Check.stringBad src t
    else if t.kind == .FstringMiddle || t.kind == .TstringMiddle then
      !(((toks.take i).foldl (Spec.Check.stackStep src) st).headD false) &&
        Spec.Check.escapesBad src t.start t.stop false
    else false

theorem escapeAt_eq (src : List Nat) (toks : List Spec.Tok) (i : Nat) :
    Spec.Check.escapeAt src toks i = escAtFrom src [] toks i := by
  unfold Spec.Check.escapeAt escAtFrom Spec.Check.rawAt
  rfl

theorem escAtFrom_zero (src : List Nat) (st : List Bool) (t : Spec.Tok) (r : List Spec.Tok) :
    escAtFrom src st (t :: r) 0 = tokBad src st t := by
  simp [escAtFrom, tokBad]

theorem escAtFrom_succ (src : List Nat) (st : List Bool) (t : Spec.Tok) (r : List Spec.Tok)
    (i : Nat) :
    escAtFrom src st (t :: r) (i + 1) = escAtFrom src (Spec.Check.stackStep src st t) r i := by
  simp [escAtFrom]

theorem esc_iff (src : List Nat) (L : List Spec.Tok) :
    ∀ st, (∃ i, i < L.length ∧ escAtFrom src st L i = true) ↔ escBad src st L = true := by
  induction L with
  | nil => intro st; simp [escBad, escAtFrom]
  | cons t r ih =>
    intro st
    rw [escBad]
    constructor
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero =>
        rw [escAtFrom_zero] at h
        simp [h]
      | succ i =>
        rw [escAtFrom_succ] at h
        have := (ih _).mp ⟨i, by simp at hi; scalar_tac, h⟩
        simp [this]
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0, by simp, by rw [escAtFrom_zero]; exact h⟩
      · obtain ⟨i, hi, hm⟩ := (ih _).mpr h
        exact ⟨i + 1, by simp at hi ⊢; scalar_tac, by rw [escAtFrom_succ]; exact hm⟩

theorem escape_iff (src : List Nat) (L : List Spec.Tok) :
    Spec.escape src L ↔ escBad src [] L = true := by
  unfold Spec.escape
  rw [← esc_iff]
  simp only [escapeAt_eq]

theorem cr_split {b : Bool} {r : core.result.Result Unit error.ParseError}
    (h : CheckResult (b = true) r) :
    (b = true → ∃ o, r = .Err (.InvalidSyntax o)) ∧ (b = false → r = .Ok ()) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro hb
    cases r with
    | Ok u =>
      exact absurd hb (h1.mp (by cases u; rfl))
    | Err e => exact (h2 e rfl).imp (fun o ho => by rw [ho])
  · intro hb
    exact h1.mpr (by simp [hb])

theorem middle_escapes_eq (source : Slice U8) (tok : token.Token) (nest : check.Nest)
    (st : List Bool) (hinv : NestAbs nest st) :
    check.middle_escapes source tok nest ⦃ r =>
      CheckResult ((!(st.headD false) && Spec.Check.escapesBad (parser.specSrc source)
        tok.range.start.val tok.range.«end».val false) = true) r ⦄ := by
  unfold check.middle_escapes
  step with top_is_raw_eq nest st hinv as ⟨b, hb⟩
  split
  next h =>
    simp only [WP.spec_ok]
    have : st.headD false = true := by rw [← hb]; exact h
    exact CheckResult.ok (by simp only [this, Bool.not_true, Bool.false_and]; simp)
  next h =>
    have : st.headD false = false := by rw [← hb]; simpa using h
    step with scan_escapes_eq source tok.range.start tok.range.«end» false as ⟨s, hs⟩
    step with scan_result_eq s _ hs as ⟨r, hr⟩
    simp only [this, Bool.not_false, Bool.true_and]
    exact hr

end seedbed_python.checkpass
