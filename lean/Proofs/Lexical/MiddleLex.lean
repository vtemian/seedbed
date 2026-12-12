import Proofs.Lexical.StringScan
import Proofs.Lexical.MiddleModel
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Middles

open Spec.Lexical

def interpolatedOf (c : seedbed_python.lexer.interpolated_string.Context) : Interpolated :=
  ⟨match c.interpolation with
    | .Format => false
    | .Template => true, c.raw, ⟨c.quote.val, c.triple⟩, c.opening.val⟩

def middleOf (c : seedbed_python.lexer.interpolated_string.Context) : Option Middle :=
  match c.part with
  | .Text => some ⟨interpolatedOf c, false, false⟩
  | .Field => none
  | .Spec => some ⟨interpolatedOf c, true, true⟩
  | .ResumedSpec => some ⟨interpolatedOf c, true, false⟩

def Step (m : Middle) (s : List Nat) (p : Nat) (named : Bool) :
    core.result.Result (Usize × Bool) seedbed_python.error.LexError → Prop
  | .Ok (e, named') => p < e.val ∧ e.val ≤ s.length ∧ scan m s p named = scan m s e.val named'
  | .Err x => scan m s p named = .error (seedbed_python.specErr x)

end Proofs.Lexical.Middles

namespace seedbed_python.lexer.interpolated_string

open Proofs.Lexical.Middles Proofs.Lexical.Strings parser

theorem middle_facts (c : Context) (m : Spec.Lexical.Middle) (hm : middleOf c = some m) :
    m.string = interpolatedOf c ∧ is_spec c = ok m.in_field ∧
      doubles_braces c = ok (!m.in_format_spec) ∧ is_text c = ok (!m.in_field) ∧
      (m.in_format_spec = true → m.in_field = true) := by
  unfold middleOf at hm
  cases hp : c.part <;> rw [hp] at hm <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;>
    subst hm <;> simp [is_spec, is_text, doubles_braces, hp]

theorem u8_decide (a b : U8) : decide (a = b) = (a.val == b.val) := by
  by_cases h : a = b
  · subst h
    simp
  · have : a.val ≠ b.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem byte_ne (byte : U8) (x : Nat) (b : U8) (hb : byte.val = x) (h : ¬ byte = b) : x ≠ b.val :=
  fun e => h (UScalar.eq_of_val_eq (hb.trans e))

theorem closes_eq (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (hms : m.string = interpolatedOf c) (hq : QuoteOk m) :
    closes source pos c ⦃ b =>
      b = (Spec.Lexical.f_quote m.string).isPrefixOf ((specSrc source).drop pos.val) ⦄ := by
  have hq0 := quote_ne_zero m hq
  have hqc : m.string.quote.char = c.quote.val := by rw [hms]; rfl
  have htr : m.string.quote.triple = c.triple := by rw [hms]; rfl
  rw [quote_prefix _ hq0, getD_of_drop, getD_of_drop, getD_of_drop, Nat.add_zero, hqc, htr]
  rw [hqc] at hq0
  unfold closes
  step with lexer.name.byte_at_getD as ⟨b0, hb0⟩
  split
  · rename_i h0
    have e0 : (specSrc source).getD pos.val 0 = c.quote.val := by rw [← hb0, h0]
    have hlt : pos.val < source.length := lexer.name.lt_of_getD source _ (by rw [e0]; scalar_tac)
    split
    · rename_i htrue
      step as ⟨i1, hi1⟩
      step with lexer.name.byte_at_getD as ⟨b1, hb1⟩
      split
      · rename_i h1
        have e1 : (specSrc source).getD (pos.val + 1) 0 = c.quote.val := by rw [← hi1, ← hb1, h1]
        have hlt1 : pos.val + 1 < source.length :=
          lexer.name.lt_of_getD source _ (by rw [e1]; scalar_tac)
        step as ⟨i3, hi3⟩
        step with lexer.name.byte_at_getD as ⟨b2, hb2⟩
        rw [hi3] at hb2
        simp only [List.getD_eq_getElem?_getD] at *
        simp [u8_decide, hb2, e0, e1, htrue]
      · rename_i h1
        have n1 : (specSrc source).getD (pos.val + 1) 0 ≠ c.quote.val := by
          rw [← hi1]
          exact byte_ne b1 _ c.quote hb1 h1
        simp only [List.getD_eq_getElem?_getD] at *
        simp [e0, n1, htrue]
    · rename_i htrue
      simp only [List.getD_eq_getElem?_getD] at *
      simp [e0, htrue]
  · rename_i h0
    have n0 := byte_ne b0 _ c.quote hb0 h0
    simp only [List.getD_eq_getElem?_getD] at *
    simp [n0]

theorem opens_field_eq (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (hdb : doubles_braces c = ok (!m.in_format_spec)) :
    opens_field source pos c ⦃ b =>
      b = Spec.Lexical.opens_field m ((specSrc source).drop pos.val) ⦄ := by
  unfold Spec.Lexical.opens_field
  rw [starts_open, starts_open2, getD_of_drop, getD_of_drop, Nat.add_zero]
  unfold opens_field
  step with lexer.name.byte_at_getD as ⟨b0, hb0⟩
  split
  · rename_i h0
    have e0 : (specSrc source).getD pos.val 0 = 123 := by rw [← hb0, h0]; rfl
    have hlt : pos.val < source.length := lexer.name.lt_of_getD source _ (by rw [e0]; decide)
    rw [hdb]
    cases hf : m.in_format_spec
    · simp only [Bool.not_false, ↓reduceIte, bind_ok]
      step as ⟨i1, hi1⟩
      step with lexer.name.byte_at_getD as ⟨b1, hb1⟩
      have : (b1 = 123#u8) ↔ (b1.val = 123) := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      rw [hi1] at hb1
      simp only [List.getD_eq_getElem?_getD] at *
      simp [e0, ← hb1, this]
      by_cases hh : b1.val = 123 <;> simp [hh]
    · simp only [List.getD_eq_getElem?_getD] at *
      simp [e0]
  · rename_i h0
    have n0 := byte_ne b0 _ 123#u8 hb0 h0
    have n0' : (specSrc source).getD pos.val 0 ≠ 123 := n0
    simp only [List.getD_eq_getElem?_getD] at *
    simp [n0']

theorem closes_spec_eq (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (hsp : is_spec c = ok m.in_field) :
    closes_spec source pos c ⦃ b =>
      b = Spec.Lexical.closes_field m ((specSrc source).drop pos.val) ⦄ := by
  unfold Spec.Lexical.closes_field
  rw [starts_close, getD_of_drop, Nat.add_zero]
  unfold closes_spec
  step with lexer.name.byte_at_getD as ⟨b0, hb0⟩
  split
  · rename_i h0
    have e0 : (specSrc source).getD pos.val 0 = 125 := by rw [← hb0, h0]; rfl
    rw [hsp]
    simp only [List.getD_eq_getElem?_getD] at *
    simp [e0]
  · rename_i h0
    have n0' : (specSrc source).getD pos.val 0 ≠ 125 := byte_ne b0 _ 125#u8 hb0 h0
    simp only [List.getD_eq_getElem?_getD] at *
    simp [n0']

theorem text_stops_eq (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle) (named : Bool)
    (hm : middleOf c = some m) (hq : QuoteOk m) :
    text_stops source pos c named ⦃ b =>
      b = ((Spec.Lexical.f_quote m.string).isPrefixOf ((specSrc source).drop pos.val) ||
        Spec.Lexical.opens_field m ((specSrc source).drop pos.val) ||
        (!named && Spec.Lexical.closes_field m ((specSrc source).drop pos.val))) ⦄ := by
  obtain ⟨hms, hsp, hdb, _, _⟩ := middle_facts c m hm
  unfold text_stops
  step with closes_eq source pos c m hms hq as ⟨b, hb⟩
  split
  · rename_i h
    simp [← hb, h]
  · rename_i h
    step with opens_field_eq source pos c m hdb as ⟨b1, hb1⟩
    split
    · rename_i h1
      simp [← hb, ← hb1, h1]
    · rename_i h1
      have hb' : b = false := by simpa using h
      have hb1' : b1 = false := by simpa using h1
      cases named
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (closes_spec_eq source pos c m hsp)
        intro r hr
        rw [hr, ← hb, ← hb1, hb', hb1']
        simp
      · simp [← hb, ← hb1, hb', hb1']

end seedbed_python.lexer.interpolated_string
