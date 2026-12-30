import Proofs.CSS.Run
import Spec.CSS.Token
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem fallbackToken_advances {src : Source} {p : Nat} (h : p < src.length) :
    (fallbackToken src p).Advances src.length p := by
  obtain ⟨lo, hi⟩ := peek_progress h
  have hn := mt (@peek_zero src p).mp (Nat.not_le_of_lt h)
  simp only [fallbackToken, ite_eq_right hn]
  split
  · obtain ⟨a, b⟩ := runEnd_bounds hi .spaces
    exact ⟨rfl, Nat.lt_of_lt_of_le lo a, b, by simp⟩
  · exact ⟨rfl, lo, hi, punctuation_live _⟩

end Spec.CSS

namespace seedbed_css

def specKind : token.CssKind → Spec.CSS.Kind
  | .Bom => .bom
  | .Whitespace => .whitespace
  | .Comment => .comment
  | .Ident => .ident
  | .Function => .function
  | .AtKeyword => .atKeyword
  | .Hash => .hash
  | .IdHash => .idHash
  | .String => .string
  | .BadString => .badString
  | .Url => .url
  | .BadUrl => .badUrl
  | .Delim => .delim
  | .Number => .number
  | .Percentage => .percentage
  | .Dimension => .dimension
  | .Cdo => .cdo
  | .Cdc => .cdc
  | .Colon => .colon
  | .Semicolon => .semicolon
  | .Comma => .comma
  | .OpenParen => .openParen
  | .CloseParen => .closeParen
  | .OpenBracket => .openBracket
  | .CloseBracket => .closeBracket
  | .OpenBrace => .openBrace
  | .CloseBrace => .closeBrace
  | .Eof => .eof

def specToken (t : token.Token) : Spec.CSS.Token := ⟨specKind t.kind, t.start.val, t.stop.val⟩

namespace token

@[step]
theorem punctuation_spec (c : U32) :
    punctuation c ⦃ r => specKind r = Spec.CSS.punctuation c.val ⦄ := by
  unfold punctuation
  split <;> simp only [WP.spec_ok]
  all_goals try rfl
  simp_all [Spec.CSS.punctuation, specKind, u32_eq_iff]
  split_ifs <;> first | rfl | contradiction

@[step]
theorem fallback_token_spec (src : Slice U8) (p : Usize) :
    fallback_token src p ⦃ r => specToken r = Spec.CSS.fallbackToken (specSource src) p.val ⦄ := by
  unfold fallback_token Spec.CSS.fallbackToken
  step as ⟨s, hs⟩
  have zero : s.value = 0#u32 ↔ s.value.val = 0 := u32_eq_iff _ _
  simp only [← hs, specScalar, zero]
  split
  · simp [specToken, specKind, Spec.CSS.eof, specSource_length]
  · step as ⟨b, hb⟩
    rw [← hb]
    split
    · step as ⟨q, hq⟩
      simp [specToken, specKind, hq, run.specRun]
    · step as ⟨k, hk⟩
      simp [specToken, hk]

end token
end seedbed_css
