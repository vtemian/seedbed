import Spec.TypeScript.Lexical.Keyword
import Spec.TypeScript.Lexical.Projection

namespace Spec.TypeScript

def keywordKinds : List TokenKind := tokenKinds.filter fun k => k.name.startsWith "kw"

theorem keywordKinds_names :
    keywordKinds.map TokenKind.name = wordTable.map (fun w => "kw" ++ w.text.capitalize) := by
  decide +kernel

theorem keywordKinds_length : keywordKinds.length = wordTable.length := by
  simpa using congrArg List.length keywordKinds_names

private theorem keywordKinds_valid :
    keywordKinds.Nodup ∧ wordTable.Nodup ∧ TokenKind.eof ∉ keywordKinds := by decide +kernel

def Word.kind (w : Word) : TokenKind :=
  keywordKinds[wordTable.idxOf w]?.getD .identifier

def TokenKind.word (k : TokenKind) : Option Word :=
  wordTable[keywordKinds.idxOf k]?

theorem Word.kind_of_not_mem {w : Word} (h : w ∉ wordTable) : w.kind = .identifier := by
  rw [kind, List.idxOf_eq_length h, List.getElem?_eq_none (Nat.le_of_eq keywordKinds_length)]
  rfl

theorem Word.kind_word {w : Word} (h : w ∈ wordTable) : w.kind.word = some w := by
  have i := List.idxOf_lt_length_iff.mpr h
  have j := Nat.lt_of_lt_of_eq i keywordKinds_length.symm
  rw [TokenKind.word, kind, List.getElem?_eq_getElem j, Option.getD_some,
    keywordKinds_valid.1.idxOf_getElem _ j, List.getElem?_eq_getElem i, List.getElem_idxOf i]

theorem Word.kind_ne_eof {w : Word} (h : w ∈ wordTable) : w.kind ≠ .eof := by
  have j := Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr h) keywordKinds_length.symm
  rw [kind, List.getElem?_eq_getElem j, Option.getD_some]
  exact fun he => keywordKinds_valid.2.2 (he ▸ List.getElem_mem j)

theorem TokenKind.word_iff {k : TokenKind} {w : Word} :
    k.word = some w ↔ w ∈ wordTable ∧ w.kind = k := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have j := Nat.lt_of_lt_of_eq i keywordKinds_length.symm
    refine ⟨List.getElem_mem i, ?_⟩
    rw [Word.kind, keywordKinds_valid.2.1.idxOf_getElem _ i, List.getElem?_eq_getElem j,
      List.getElem_idxOf j, Option.getD_some]
  · rintro ⟨h, rfl⟩
    exact Word.kind_word h

end Spec.TypeScript
