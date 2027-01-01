import Proofs.CSS.Spelling
import Proofs.CSS.Token
import Spec.CSS.Selector.Attribute
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.attribute

open Spec.CSS.Selector

def specAttribute : CssAttribute → Attribute
  | .Start => .start
  | .Wildcard => .wildcard
  | .LocalName => .localName
  | .Bare => .bare
  | .Bar => .bar
  | .After => .after
  | .Equals => .equals
  | .Value => .value
  | .Modifier => .modifier
  | .Done => .done
  | .Invalid => .invalid

private def specSymbol : Symbol → AttrSymbol
  | .Skip => .skip
  | .Space => .space
  | .Ident => .ident
  | .Flag => .flag
  | .String => .string
  | .Star => .star
  | .Bar => .bar
  | .Equal => .equal
  | .Matcher => .matcher
  | .Other => .other

private theorem delim_spec (c : U32) :
    delim c ⦃ r => specSymbol r = attrDelim c.val ⦄ := by
  unfold delim
  split <;> simp only [WP.spec_ok]
  all_goals try rfl
  simp_all [attrDelim, specSymbol, u32_eq_iff]
  split_ifs <;> first | rfl | contradiction | (rename_i h; rcases h with h | h | h <;> contradiction)

@[step]
private theorem symbol_spec (src : Slice U8) (t : token.Token) :
    symbol src t ⦃ r => specSymbol r = attrSymbol (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [symbol, attrSymbol, specToken, h, specKind, lift, specSymbol]
  · step as ⟨i, hi⟩
    change i = Spec.CSS.nameMatches (specSource src) t.start.val t.stop.val [105] at hi
    rw [← hi]
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨s, hs⟩
      change s = Spec.CSS.nameMatches (specSource src) t.start.val t.stop.val [115] at hs
      rw [← hs]
      cases s <;> exact (WP.spec_ok _).mpr rfl
    · exact (WP.spec_ok _).mpr rfl
  · step as ⟨s, hs⟩
    rw [← hs]
    exact delim_spec s.value

private theorem shift_spec (a : CssAttribute) (s : Symbol) :
    shift a s ⦃ r => specAttribute r = (specAttribute a).shift (specSymbol s) ⦄ := by
  cases s <;> cases a <;>
    simp only [shift, require, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

@[step]
theorem attribute_step_spec (src : Slice U8) (a : CssAttribute) (t : token.Token) :
    attribute_step src a t ⦃ r => specAttribute r =
      attributeStep (specSource src) (specAttribute a) (specToken t) ⦄ := by
  unfold attribute_step attributeStep
  step as ⟨s, hs⟩
  rw [← hs]
  exact shift_spec a s

@[step]
theorem attribute_complete_spec (a : CssAttribute) :
    attribute_complete a ⦃ r => r = attributeComplete (specAttribute a) ⦄ := by
  cases a <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.attribute
