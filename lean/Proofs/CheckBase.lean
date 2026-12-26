import Aeneas
import SeedbedPython.Funs
import Proofs.Parser.Bridge
import Spec.Checks
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def sigToks (tokens : Slice token.Token) : List Spec.Tok :=
  (tokens.val.map parser.specTok).filter Spec.isSignificant

def CheckResult (bad : Prop) (r : core.result.Result Unit error.ParseError) : Prop :=
  (r = .Ok () ↔ ¬ bad) ∧ ∀ e, r = .Err e → ∃ o, e = .InvalidSyntax o

theorem byteAt_eq (source : Slice U8) (p : Nat) :
    Spec.Check.byteAt (parser.specSrc source) p = (source.val[p]!).val := by
  unfold Spec.Check.byteAt parser.specSrc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases source.val[p]? <;> simp

theorem byte_at_eq (source : Slice U8) (pos : Usize) :
    check.byte_at source pos ⦃ b => b.val = Spec.Check.byteAt (parser.specSrc source) pos.val ⦄ := by
  unfold check.byte_at
  dsimp only
  split
  next hlt =>
    step as ⟨b, hb⟩
    rw [byteAt_eq, hb]
    have h' : pos.val < source.val.length := by scalar_tac
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h']
  next hlt =>
    simp only [WP.spec_ok]
    rw [byteAt_eq]
    have h' : source.val.length ≤ pos.val := by scalar_tac
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h']


@[step]
theorem kind_eq_String (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.String ⦃ r => r = decide (k = token.TokenKind.String) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_FstringEnd (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.FstringEnd ⦃ r => r = decide (k = token.TokenKind.FstringEnd) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_TstringEnd (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.TstringEnd ⦃ r => r = decide (k = token.TokenKind.TstringEnd) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_FstringStart (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.FstringStart ⦃ r => r = decide (k = token.TokenKind.FstringStart) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_TstringStart (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.TstringStart ⦃ r => r = decide (k = token.TokenKind.TstringStart) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_Name (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.Name ⦃ r => r = decide (k = token.TokenKind.Name) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_Exclamation (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.Exclamation ⦃ r => r = decide (k = token.TokenKind.Exclamation) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

@[step]
theorem kind_eq_Number (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k token.TokenKind.Number ⦃ r => r = decide (k = token.TokenKind.Number) ⦄ := by
  unfold token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem is_significant_eq (kind : token.TokenKind) :
    check.is_significant kind ⦃ b => b = Spec.isSignificant ⟨kind, 0, 0⟩ ⦄ := by
  unfold check.is_significant core.cmp.PartialEq.ne.trait_default
  cases kind <;>
    simp [core.cmp.PartialEq.ne.default, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      Spec.isSignificant, token.TokenKind.read_discriminant]

theorem is_string_start_eq (kind : token.TokenKind) :
    check.is_string_start kind ⦃ b => b = Spec.Check.isStringStart kind ⦄ := by
  unfold check.is_string_start
  step*
  all_goals simp_all [Spec.Check.isStringStart, beq_eq_decide]

theorem is_string_end_eq (kind : token.TokenKind) :
    check.is_string_end kind ⦃ b => b = Spec.Check.isStringEnd kind ⦄ := by
  unfold check.is_string_end
  step*
  all_goals simp_all [Spec.Check.isStringEnd, beq_eq_decide]

theorem u8_eq_iff (b c : U8) : b = c ↔ b.val = c.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem is_quote_eq (byte : U8) :
    check.is_quote byte ⦃ b => b = Spec.Check.isQuote byte.val ⦄ := by
  unfold check.is_quote Spec.Check.isQuote
  split
  · simp_all
  · rename_i h
    have h' : byte.val ≠ 39 := fun e => h (by rw [u8_eq_iff]; simpa using e)
    simp [u8_eq_iff, h', beq_eq_decide]

theorem padded_ascii (src : List Nat) (p e : Nat) (h : src.length ≤ p) :
    (Spec.Check.bytesIn src p e).all Spec.Check.isAscii = true := by
  simp [Spec.Check.bytesIn, List.drop_append, List.drop_eq_nil_of_le h, Spec.Check.isAscii]

theorem bytesIn_of_le (src : List Nat) (a b : Nat) (h : b ≤ a) :
    Spec.Check.bytesIn src a b = [] := by
  unfold Spec.Check.bytesIn
  have : b - a = 0 := by scalar_tac
  rw [this]
  rfl

theorem bytesIn_cons (src : List Nat) (a b : Nat) (h : a < b) :
    Spec.Check.bytesIn src a b = Spec.Check.byteAt src a :: Spec.Check.bytesIn src (a + 1) b := by
  unfold Spec.Check.bytesIn
  have hl : a < (src ++ List.replicate b 0).length := by simp; scalar_tac
  rw [List.drop_eq_getElem_cons hl]
  have e : b - a = (b - (a + 1)) + 1 := by scalar_tac
  rw [e, List.take_succ_cons]
  congr 1
  unfold Spec.Check.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem_append]
  split
  · simp [*]
  · rename_i hn
    simp [List.getElem?_eq_none (Nat.not_lt.mp hn)]


def pre (src : List Nat) (a b : Nat) : List Nat :=
  (Spec.Check.bytesIn src a b).takeWhile (fun x => !Spec.Check.isQuote x)

theorem pre_of_le (src : List Nat) (a b : Nat) (h : b ≤ a) : pre src a b = [] := by
  unfold pre
  rw [bytesIn_of_le src a b h]
  rfl

theorem pre_cons_quote (src : List Nat) (a b : Nat) (h : a < b)
    (hq : Spec.Check.isQuote (Spec.Check.byteAt src a) = true) : pre src a b = [] := by
  unfold pre
  rw [bytesIn_cons src a b h]
  simp [hq]

theorem pre_cons_other (src : List Nat) (a b : Nat) (h : a < b)
    (hq : Spec.Check.isQuote (Spec.Check.byteAt src a) = false) :
    pre src a b = Spec.Check.byteAt src a :: pre src (a + 1) b := by
  unfold pre
  rw [bytesIn_cons src a b h]
  simp [hq]

theorem if2_eq (i : U8) (a c : Nat) (acc : Bool) (ha : a < 256) (hc : c < 256) :
    (if i = a#u8 then ok true else if i = c#u8 then ok true else ok acc) =
      ok (acc || (i.val == a || i.val == c)) := by
  by_cases h1 : i.val = a <;> by_cases h2 : i.val = c <;>
    simp [u8_eq_iff, h1, h2]

theorem byteAt_past (src : List Nat) (p : Nat) (h : src.length ≤ p) :
    Spec.Check.byteAt src p = 0 := by
  simp [Spec.Check.byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem next_text_byte_eq (source : Slice U8) (pos e : Usize) (h : pos.val < e.val) :
    check.next_text_byte source pos e ⦃ r =>
      pos.val < r.val ∧
        (r.val = pos.val + 1 ∨ ((parser.specSrc source).length ≤ pos.val ∧ r.val = e.val)) ⦄ := by
  unfold check.next_text_byte
  dsimp only
  split
  · step as ⟨r, hr⟩
    exact ⟨by scalar_tac, Or.inl hr⟩
  · rw [WP.spec_ok]
    simp only [parser.specSrc, List.length_map]
    exact ⟨h, Or.inr ⟨by scalar_tac, trivial⟩⟩

theorem pre_past (src : List Nat) (a b : Nat) (h : src.length ≤ a) (hle : a ≤ b) :
    a + (pre src a b).length = b ∧
    (pre src a b).any (fun c => c == 114 || c == 82) = false ∧
    (pre src a b).any (fun c => c == 98 || c == 66) = false := by
  by_cases hab : a < b
  · have hb := byteAt_past src a h
    rw [pre_cons_other src a b hab (by simp [hb, Spec.Check.isQuote]), hb]
    obtain ⟨hl, hr, hy⟩ := pre_past src (a + 1) b (Nat.le_succ_of_le h) hab
    simp [hr, hy]
    scalar_tac
  · rw [pre_of_le src a b (by scalar_tac)]
    simp [Nat.le_antisymm hle (Nat.not_lt.mp hab)]
termination_by b - a
decreasing_by scalar_decr_tac

theorem string_prefix_loop_eq (source : Slice U8) (e pos : Usize) (raw bytes : Bool) :
    check.string_prefix_loop source e pos raw bytes ⦃ r =>
      r.1.val = pos.val + (pre (parser.specSrc source) pos.val e.val).length ∧
      r.2.1 = (raw || (pre (parser.specSrc source) pos.val e.val).any
        (fun b => b == 114 || b == 82)) ∧
      r.2.2 = (bytes || (pre (parser.specSrc source) pos.val e.val).any
        (fun b => b == 98 || b == 66)) ⦄ := by
  unfold check.string_prefix_loop
  split
  next hlt =>
    step with byte_at_eq source pos as ⟨i, hi⟩
    step with is_quote_eq as ⟨b, hb⟩
    rw [hi] at hb
    split
    next hq =>
      have hb1 : Spec.Check.isQuote (Spec.Check.byteAt (parser.specSrc source) pos.val) = true := by
        rw [← hb]; exact hq
      rw [pre_cons_quote _ _ _ (by scalar_tac) hb1]
      simp
    next hq =>
      have hb' : Spec.Check.isQuote (Spec.Check.byteAt (parser.specSrc source) pos.val) = false := by
        rw [← hb]; simpa using hq
      rw [pre_cons_other _ _ _ (by scalar_tac) hb', if2_eq i 114 82 raw (by scalar_tac) (by scalar_tac),
        if2_eq i 98 66 bytes (by scalar_tac) (by scalar_tac)]
      simp only [bind_ok]
      step with next_text_byte_eq source pos e (by scalar_tac) as ⟨pos1, hnext, hpos1⟩
      step with string_prefix_loop_eq source e pos1 as ⟨r, h1, h2, h3⟩
      rcases hpos1 with hpos1 | ⟨hp, hend⟩
      · rw [hpos1] at h1 h2 h3
        rw [← hi] at *
        refine ⟨by simp; scalar_tac, ?_, ?_⟩
        · rw [h2]; simp [Bool.or_assoc]
        · rw [h3]; simp [Bool.or_assoc]
      · rw [hend, pre_of_le _ _ _ (Nat.le_refl _)] at h1 h2 h3
        obtain ⟨hl, hr, hy⟩ := pre_past _ (pos.val + 1) e.val (Nat.le_succ_of_le hp) (by scalar_tac)
        rw [byteAt_past _ _ hp] at hi ⊢
        simp [hi] at h1 h2 h3
        simp [hr, hy, h1, h2, h3]
        scalar_tac
  next hge =>
    rw [pre_of_le _ _ _ (by scalar_tac)]
    simp
termination_by e.val - pos.val
decreasing_by scalar_decr_tac


theorem string_prefix_eq (source : Slice U8) (start e : Usize) :
    check.string_prefix source start e ⦃ p =>
      p.quote_at.val = (Spec.Check.stringPrefix (parser.specSrc source) start.val e.val).quoteAt ∧
      p.raw = (Spec.Check.stringPrefix (parser.specSrc source) start.val e.val).raw ∧
      p.bytes = (Spec.Check.stringPrefix (parser.specSrc source) start.val e.val).bytes ⦄ := by
  unfold check.string_prefix
  step with string_prefix_loop_eq source e start false false as ⟨r, raw, bytes, h1, h2, h3⟩
  simp only [Bool.false_or] at h2 h3
  unfold Spec.Check.stringPrefix
  exact ⟨h1, h2, h3⟩

theorem is_bytes_literal_eq (source : Slice U8) (tok : token.Token) :
    check.is_bytes_literal source tok ⦃ b =>
      b = Spec.Check.isBytesLiteral (parser.specSrc source) (parser.specTok tok) ⦄ := by
  unfold check.is_bytes_literal
  step with kind_eq_String as ⟨b, hb⟩
  split
  · step with string_prefix_eq source tok.range.start tok.range.«end» as ⟨p, h1, h2, h3⟩
    simp_all [Spec.Check.isBytesLiteral, parser.specTok]
  · simp_all [Spec.Check.isBytesLiteral, parser.specTok, beq_eq_decide]


def sigDrop (tokens : Slice token.Token) (i : Nat) : List Spec.Tok :=
  ((tokens.val.drop i).map parser.specTok).filter Spec.isSignificant

theorem sigDrop_zero (tokens : Slice token.Token) : sigDrop tokens 0 = sigToks tokens := by
  simp [sigDrop, sigToks]

theorem sigDrop_end (tokens : Slice token.Token) (i : Nat) (h : tokens.length ≤ i) :
    sigDrop tokens i = [] := by
  have : tokens.val.length ≤ i := by scalar_tac
  simp [sigDrop, List.drop_eq_nil_of_le this]

theorem sigDrop_cons (tokens : Slice token.Token) (i : Nat) (t : token.Token)
    (hlt : i < tokens.val.length) (ht : t = tokens.val[i]) :
    sigDrop tokens i = (if Spec.isSignificant (parser.specTok t) = true then [parser.specTok t] else []) ++
      sigDrop tokens (i + 1) := by
  unfold sigDrop
  rw [List.drop_eq_getElem_cons hlt, ← ht]
  simp only [List.map_cons, List.filter_cons]
  split <;> simp_all

@[step]
theorem refuse_eq (offset : Usize) :
    check.refuse offset ⦃ e => e = .InvalidSyntax offset ⦄ := by
  unfold check.refuse
  simp

theorem from_residual_err (e : error.ParseError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame error.ParseError) (.Err e) ⦃ r => r = .Err e ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]


theorem CheckResult.ok {bad : Prop} (h : ¬ bad) : CheckResult bad (.Ok ()) := by
  refine ⟨⟨fun _ => h, fun _ => rfl⟩, ?_⟩
  intro e he
  cases he

theorem CheckResult.err {bad : Prop} (h : bad) (e : error.ParseError)
    (he : ∃ o, e = .InvalidSyntax o) : CheckResult bad (.Err e) := by
  refine ⟨⟨(fun hh => nomatch hh), fun hh => absurd h hh⟩, ?_⟩
  intro e' he'
  cases he'
  exact he

theorem CheckResult.congr {bad bad' : Prop} (h : bad ↔ bad') {r : core.result.Result Unit error.ParseError}
    (hr : CheckResult bad r) : CheckResult bad' r :=
  ⟨hr.1.trans (not_congr h), hr.2⟩

end seedbed_python.checkpass
