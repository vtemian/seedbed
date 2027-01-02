import Proofs.PackedTokens
import Proofs.Parser.Bridge
import Spec.Lexical.Basic
open Aeneas Aeneas.Std Result

namespace seedbed_python

open parser

def specErr : error.LexError → Spec.Lexical.LexError
  | .UnexpectedByte offset => .UnexpectedByte offset.val
  | .NullByte offset => .NullByte offset.val
  | .UnsupportedEncoding offset => .UnsupportedEncoding offset.val
  | .InconsistentTabs offset => .InconsistentTabs offset.val
  | .TooManyIndentLevels offset => .TooManyIndentLevels offset.val
  | .IndentTooWide offset => .IndentTooWide offset.val
  | .InconsistentDedent offset => .InconsistentDedent offset.val
  | .UnmatchedBracket offset => .UnmatchedBracket offset.val
  | .UnclosedBracket offset => .UnclosedBracket offset.val
  | .TooManyNestedBrackets offset => .TooManyNestedBrackets offset.val
  | .TooManyNestedStrings offset => .TooManyNestedStrings offset.val
  | .TooManyNestedFields offset => .TooManyNestedFields offset.val

def specEnd : core.result.Result Usize error.LexError → Except Spec.Lexical.LexError Nat
  | .Ok e => .ok e.val
  | .Err x => .error (specErr x)

def specResult :
    core.result.Result (alloc.vec.Vec token.Token) error.LexError →
      Except Spec.Lexical.LexError (List Spec.Tok)
  | .Ok ts => .ok (specToks ts)
  | .Err x => .error (specErr x)

def specPacked (tokens : packed.PackedTokens) : List Spec.Tok :=
  tokens.val.map specTok

def specPackedResult :
    core.result.Result packed.PackedTokens error.LexError →
      Except Spec.Lexical.LexError (List Spec.Tok)
  | .Ok ts => .ok (specPacked ts)
  | .Err x => .error (specErr x)

def expandTokens (r : core.result.Result packed.PackedTokens error.LexError) :
    Result (core.result.Result (alloc.vec.Vec token.Token) error.LexError) := do
  match r with
  | .Ok ts =>
    let tokens ← packed.PackedTokens.into_tokens ts
    ok (.Ok tokens)
  | .Err e => ok (.Err e)

theorem expandTokens_spec (r : core.result.Result packed.PackedTokens error.LexError)
    (hl : match r with
      | .Ok ts => ts.val.length ≤ Usize.max
      | .Err _ => True) :
    expandTokens r ⦃ v => specResult v = specPackedResult r ⦄ := by
  cases r with
  | Ok ts =>
    unfold expandTokens
    step with packed.into_tokens_spec ts hl as ⟨v, hv⟩
    simp only [specResult, specToks, hv, specPackedResult, specPacked]
  | Err _ => exact (WP.spec_ok _).mpr rfl

theorem specErr_injective (a b : error.LexError) (h : specErr a = specErr b) : a = b := by
  cases a <;> cases b <;> simp only [specErr, reduceCtorEq] at h <;>
    simp only [Spec.Lexical.LexError.UnexpectedByte.injEq, Spec.Lexical.LexError.NullByte.injEq,
      Spec.Lexical.LexError.UnsupportedEncoding.injEq, Spec.Lexical.LexError.InconsistentTabs.injEq,
      Spec.Lexical.LexError.TooManyIndentLevels.injEq, Spec.Lexical.LexError.IndentTooWide.injEq,
      Spec.Lexical.LexError.InconsistentDedent.injEq, Spec.Lexical.LexError.UnmatchedBracket.injEq,
      Spec.Lexical.LexError.UnclosedBracket.injEq, Spec.Lexical.LexError.TooManyNestedBrackets.injEq,
      Spec.Lexical.LexError.TooManyNestedStrings.injEq,
      Spec.Lexical.LexError.TooManyNestedFields.injEq] at h <;>
    rw [UScalar.eq_of_val_eq h]

theorem specTok_injective (a b : token.Token) (h : specTok a = specTok b) : a = b := by
  obtain ⟨ka, ⟨sa, ea⟩⟩ := a
  obtain ⟨kb, ⟨sb, eb⟩⟩ := b
  simp only [specTok, Spec.Tok.mk.injEq] at h
  obtain ⟨rfl, hs, he⟩ := h
  rw [UScalar.eq_of_val_eq hs, UScalar.eq_of_val_eq he]

theorem specToks_injective (a b : alloc.vec.Vec token.Token) (h : specToks a = specToks b) :
    a = b := by
  exact alloc.vec.Vec.ext a b ((List.map_injective_iff.2 (fun x y => specTok_injective x y)) h)

theorem specEnd_injective (a b : core.result.Result Usize error.LexError)
    (h : specEnd a = specEnd b) : a = b := by
  cases a <;> cases b <;> simp only [specEnd, reduceCtorEq, Except.ok.injEq, Except.error.injEq] at h
  · rw [UScalar.eq_of_val_eq h]
  · rw [specErr_injective _ _ h]

theorem specResult_injective (a b : core.result.Result (alloc.vec.Vec token.Token) error.LexError)
    (h : specResult a = specResult b) : a = b := by
  cases a <;> cases b <;>
    simp only [specResult, reduceCtorEq, Except.ok.injEq, Except.error.injEq] at h
  · rw [specToks_injective _ _ h]
  · rw [specErr_injective _ _ h]

end seedbed_python
