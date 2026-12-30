import Proofs.Rust.Line
import Spec.Rust.Token
open Aeneas Aeneas.Std Result

namespace Spec.Rust

def Joined : Nat → List Token → Prop
  | _, [] => True
  | start, t :: ts => t.start = start ∧ Joined t.stop ts

theorem expandTokens_exact (start : Nat) (ts : List Token) :
    expandTokens start (ts.map fun t => (t.kind, t.stop)) = ts ↔ Joined start ts := by
  induction ts generalizing start with
  | nil => simp [expandTokens, Joined]
  | cons t ts ih =>
    cases t
    simp [expandTokens, Joined, ih]
    exact fun _ => eq_comm

theorem expandTokens_length (start : Nat) (ts : List (TokenKind × Nat)) :
    (expandTokens start ts).length = ts.length := by
  induction ts generalizing start with
  | nil => rfl
  | cons t ts ih => simp [expandTokens, ih]

theorem expandTokens_first (start : Nat) (ts : List (TokenKind × Nat)) :
    (expandTokens start ts)[0]? = ts[0]?.map fun t => ⟨t.1, start, t.2⟩ := by
  cases ts <;> rfl

theorem expandTokens_next (start i : Nat) (ts : List (TokenKind × Nat)) :
    (expandTokens start ts)[i + 1]? =
      ts[i]?.bind fun prev => ts[i + 1]?.map fun t => ⟨t.1, prev.2, t.2⟩ := by
  induction i generalizing start ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t ts => exact expandTokens_first t.2 ts
  | succ i ih =>
    cases ts with
    | nil => rfl
    | cons t ts => exact ih t.2 ts

end Spec.Rust

namespace seedbed_rust.token

def specKind : TokenKind → Spec.Rust.TokenKind
  | .Bom => .bom
  | .Shebang => .shebang
  | .Whitespace => .whitespace
  | .Line style => .line (line.specStyle style)
  | .Block style => .block (line.specStyle style)
  | .Word => .word
  | .OpenParen => .openParen
  | .CloseParen => .closeParen
  | .OpenBracket => .openBracket
  | .CloseBracket => .closeBracket
  | .OpenBrace => .openBrace
  | .CloseBrace => .closeBrace
  | .Eof => .eof

def specEntry (t : Token) : Spec.Rust.TokenKind × Nat := (specKind t.kind, t.stop.val)

def specIssue : LexIssue → Spec.Rust.LexIssue
  | .BareCr => .bareCr
  | .Unterminated style => .unterminated (line.specStyle style)
  | .InvalidUtf8 => .invalidUtf8
  | .Unsupported => .unsupported
  | .SourceTooLong => .sourceTooLong
  | .TokenLimit => .tokenLimit

def specError (e : LexError) : Spec.Rust.LexError :=
  ⟨specIssue e.issue, e.start.val, e.stop.val⟩

def specScan (pos : Usize) :
    core.result.Result (Option (TokenKind × Usize)) LexError →
    Except Spec.Rust.LexError (Option Spec.Rust.Token)
  | .Err e => .error (specError e)
  | .Ok item => .ok (item.map fun p => ⟨specKind p.1, pos.val, p.2.val⟩)

@[step]
theorem pack_token_spec (kind : TokenKind) (stop : Usize) :
    pack_token kind stop ⦃ r => r.map specEntry = Spec.Rust.packToken (specKind kind) stop.val ⦄ := by
  unfold pack_token Spec.Rust.packToken
  step as ⟨r, ok, err⟩
  rw [U32.max_eq] at ok err
  by_cases h : stop.val ≤ 0xFFFF_FFFF
  · obtain ⟨x, hx, hv⟩ := ok h
    rw [hx, ite_eq_left h]
    simp [specEntry, hv]
  · rw [err (Nat.lt_of_not_ge h), ite_eq_right h]
    simp

open Spec.Rust in
@[step]
theorem token_span_spec (tokens : Slice Token) (index : Usize) :
    token_span tokens index ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = tokenSpan (tokens.val.map specEntry) index.val ⦄ := by
  unfold token_span tokenSpan
  dsimp only
  split
  · rw [List.getElem?_eq_none (by rw [expandTokens_length, List.length_map]; scalar_tac)]
    simp
  split
  next hz =>
    subst index
    rw [show (0#usize).val = 0 by rfl, expandTokens_first, List.getElem?_map]
    simp
    step as ⟨t, ht⟩
    rw [List.getElem?_eq_getElem (by scalar_tac)]
    simp [specEntry, ht]
  next hn =>
    step as ⟨prev, hp⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have h1 : prev.val < tokens.val.length := by scalar_tac
    have h2 : index.val < tokens.val.length := by scalar_tac
    have hi : index.val = prev.val + 1 := by scalar_tac
    rw [hi, expandTokens_next, ← hi, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    clear hi
    simp [specEntry, ← ha, ← hb]
    split
    · simp [show ¬a.stop.val ≤ b.stop.val by scalar_tac]
    · simp [show a.stop.val ≤ b.stop.val by scalar_tac]

end seedbed_rust.token
