import Proofs.Rust.Function
import Proofs.Rust.Spelling
open Aeneas Aeneas.Std Result

namespace seedbed_rust.terminal

open Spec.Rust

def specSpan (s : Span) : Spec.Rust.Span := ⟨s.start.val, s.stop.val⟩

def specWant : InitialTerminal → Initial.Terminal
  | .KeywordFn => .keywordFn
  | .NameMain => .nameMain
  | .OpenParen => .openParen
  | .CloseParen => .closeParen
  | .OpenBrace => .openBrace
  | .CloseBrace => .closeBrace
  | .Eof => .eof

def specError : InitialError → Initial.Error
  | .Lexical e => .lexical (token.specError e)
  | .Expected w span => .expected (specWant w) (specSpan span)
  | .InvalidStream => .invalidStream

@[step]
theorem accepts_initial_spec (src : Slice U8) (kind : token.TokenKind)
    (span : Span) (want : InitialTerminal) :
    accepts_initial src kind span want ⦃ r => r = Initial.accepts (specSource src)
      (token.specKind kind) (specSpan span) (specWant want) ⦄ := by
  cases want <;> cases kind <;>
    simp only [accepts_initial, lift, Std.bind_ok, ↓reduceIte, Bool.false_eq_true, WP.spec_ok]
  all_goals first | rfl | apply spelling.spells_spec

abbrev Reply := core.result.Result (Span × Usize) InitialError

def specReply (ts : List Token) : Reply → Except Initial.Error (Spec.Rust.Span × List Token)
  | .Ok (s, next) => .ok (specSpan s, visibleSuffix ts next.val)
  | .Err e => .error (specError e)

def exactIndex (ts : List Token) (pos : Nat) : Reply → Prop
  | .Ok (_, i) => i.val = nextSignificant ts pos + 1
  | .Err _ => True

@[step]
theorem demand_initial_spec (src : Slice U8) (ts : Slice token.Token) (pos : Usize)
    (want : InitialTerminal) :
    demand_initial src ts pos want ⦃ r =>
      specReply (cursor.specTokens ts) r = Initial.demand (specSource src)
        (visibleSuffix (cursor.specTokens ts) pos.val) (specWant want) ∧
      exactIndex (cursor.specTokens ts) pos.val r ⦄ := by
  unfold demand_initial
  step as ⟨i, hi⟩
  step as ⟨pair, hp⟩
  rw [visibleSuffix_next, ← hi]
  rw [tokenSpan] at hp
  change pair.map (fun p => (p.1.val, p.2.val)) =
    ((cursor.specTokens ts)[i.val]?.bind fun t =>
      if t.start ≤ t.stop then some (t.start, t.stop) else none) at hp
  cases h : (cursor.specTokens ts)[i.val]? with
  | none =>
    rw [h] at hp
    cases pair with
    | some _ => cases hp
    | none => simp [specReply, specError, Initial.demand, exactIndex]
  | some t =>
    rw [h] at hp
    simp only [Option.bind_some] at hp
    have len := (List.getElem?_eq_some_iff.mp h).1
    simp only [cursor.specTokens, expandTokens_length, List.length_map] at len
    by_cases valid : t.start ≤ t.stop
    · rw [ite_eq_left valid] at hp
      cases pair with
      | none => cases hp
      | some p =>
        obtain ⟨a, b⟩ := p
        have hs : specSpan ⟨a, b⟩ = t.span := by
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hp)
          simp [specSpan, Token.span, h1, h2]
        step as ⟨item, ht⟩
        have hk := cursor.specTokens_kind ts i.val
        rw [h, List.getElem?_eq_getElem len, ← ht] at hk
        step as ⟨hit, he⟩
        have same : t.kind = token.specKind item.kind := Option.some.inj hk
        rw [← same, hs] at he
        simp only [Initial.demand, ite_eq_left valid, ← he]
        cases hit
        · simp [specReply, specError, hs, exactIndex]
        · simp only [↓reduceIte]
          step as ⟨next, hn⟩
          simp [specReply, exactIndex, hs, hn, hi]
    · rw [ite_eq_right valid] at hp
      cases pair with
      | some _ => cases hp
      | none => simp [specReply, specError, Initial.demand, exactIndex, valid]

end seedbed_rust.terminal
