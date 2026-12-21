import Spec.TypeScript.Lexical.Lexeme

namespace Spec.TypeScript.Initial

private theorem nameKind_ne_regex (name : IdentifierName) (hash jsx : Bool) :
    nameKind name hash jsx ≠ .regex := by
  unfold nameKind
  split
  · split <;> decide
  split
  · decide
  next word hw =>
    intro he
    have h := Word.kind_word (lookupWord_iff.mp hw).1
    rw [he, show TokenKind.regex.word = none by decide +kernel] at h
    contradiction

private theorem symbol_normal_ne_regex {src : Source} {pos stop : Nat} {first : ByteStep}
    {mode : Mode} {kind : TokenKind} (hb : readByte src pos = some first)
    (h : symbol src pos first .normal mode = .ok (kind, stop)) : kind ≠ .regex := by
  simp only [symbol, reduceCtorEq, and_false, ↓reduceIte] at h
  split at h
  next hit he =>
    cases h
    have hc : contextualPunctuator src pos .normal mode = some (kind, stop) := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa [contextualPunctuator, punctuator, hb] using he
    obtain ⟨bs, hm, _⟩ := (contextualPunctuator_suffix hc).1
    have hn : TokenKind.regex ∉ ordinaryPunctuators.map Prod.fst := by decide +kernel
    exact fun hk => hn (List.mem_map.mpr ⟨(kind, bs), hm, hk⟩)
  · contradiction

private theorem lexeme_normal_ne_regex {src : Source} {pos stop : Nat} {mode : Mode}
    {kind : TokenKind} {flags : TokenFlags}
    (h : lexeme src pos .normal mode = .ok (kind, stop, flags)) : kind ≠ .regex := by
  unfold lexeme at h
  split at h
  · cases h; decide
  next first hb =>
    split at h
    · unfold nameLexeme at h
      dsimp only at h
      split at h <;> try contradiction
      cases h
      exact nameKind_ne_regex _ _ _
    split at h
    · obtain ⟨_, _, rfl, _⟩ := stringLexeme_ok.mp h
      decide
    split at h
    · obtain ⟨t, _, rfl, _⟩ := templateLexeme_ok.mp h
      cases t.continuation <;> cases t.delimiter <;> decide
    unfold Except.map at h
    split at h
    · contradiction
    next pair he =>
      obtain ⟨_, _⟩ := pair
      cases h
      split at he
      · unfold numberLexeme at he
        split at he <;> try contradiction
        cases he
        split <;> decide
      exact symbol_normal_ne_regex hb he

theorem scan_normal_ne_regex {src : Source} {pos : Nat} {mode : Mode} {t : Token}
    (hs : scan src pos .normal mode = .ok t) : t.kind ≠ .regex := by
  unfold scan at hs
  split at hs
  · contradiction
  split at hs
  · contradiction
  split at hs
  · contradiction
  next kind stop flags hk =>
    cases hs
    simp only [goalLexeme, reduceCtorEq, false_and, ↓reduceIte] at hk
    exact lexeme_normal_ne_regex hk

end Spec.TypeScript.Initial
