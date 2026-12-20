import Proofs.TypeScript.Lexical.HexRun
import Proofs.TypeScript.Lexical.Literal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.escape

open Spec.TypeScript

def specForm : EscapeForm → Spec.TypeScript.EscapeForm
  | .Fixed => .fixed
  | .Braced => .braced

def specEscape (e : UnicodeEscape) : Spec.TypeScript.UnicodeEscape :=
  ⟨e.value.val, e.next.val, specForm e.form⟩

def specHead (p : EscapeForm × HexRun) : Spec.TypeScript.EscapeForm × Spec.TypeScript.HexRun :=
  (specForm p.1, specHex p.2)

@[step]
theorem escape_head_spec (src : Slice U8) (pos : Usize) :
    escape_head src pos ⦃ r => r.map specHead = escapeHead (specSource src) pos.val ⦄ := by
  unfold escape_head escapeHead
  step as ⟨pair, hp⟩
  rw [← hp]
  cases pair with
  | none => simp
  | some start =>
    step as ⟨brace, hb⟩
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← hb]
    cases brace with
    | none =>
      step as ⟨run, hr⟩
      simp only [Option.map_none, ← hr]
      cases run with
      | none => simp
      | some digits =>
        have hs := (matchBytes_bounds hp.symm).2 (by decide)
        have hd := (hexDigits_bounds hs (Nat.zero_le _) hr.symm).1
        dsimp only [specHex] at hd
        step as ⟨count, hc⟩
        split
        next h =>
          have he : digits.next.val - start.val = 4 := by scalar_tac
          simp [specHead, specForm, specHex, he]
        next h =>
          have hn : digits.next.val - start.val ≠ 4 := by scalar_tac
          simp [specHex, hn]
    | some first =>
      step as ⟨run, hr⟩
      have hl : (specSource src).length = (Slice.len src).val := by simp [specSource]
      simp only [Option.map_some, hl, ← hr]
      cases run <;> simp [specHex]
      split <;> simp_all
      rfl

@[step]
theorem finish_escape_spec (src : Slice U8) (form : EscapeForm) (digits : HexRun) :
    finish_escape src form digits ⦃ r =>
      r.map specEscape = finishEscape (specSource src) (specForm form, specHex digits) ⦄ := by
  unfold finish_escape
  cases form with
  | Fixed => simp [specForm, specHex, specEscape, finishEscape]
  | Braced =>
    step as ⟨stop, hs⟩
    cases stop <;> simp [specForm, specHex, specEscape, finishEscape, ← hs]

@[step]
theorem scan_unicode_escape_spec (src : Slice U8) (pos : Usize) :
    scan_unicode_escape src pos ⦃ r =>
      r.map specEscape = unicodeEscape (specSource src) pos.val ⦄ := by
  unfold scan_unicode_escape unicodeEscape
  step as ⟨head, hh⟩
  rw [← hh]
  cases head with
  | none => simp
  | some pair =>
    obtain ⟨form, digits⟩ := pair
    exact finish_escape_spec src form digits

end seedbed_typescript.scanner.escape
