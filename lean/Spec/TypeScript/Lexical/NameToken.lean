import Spec.TypeScript.Lexical.KeywordToken
import Spec.TypeScript.Lexical.Run

namespace Spec.TypeScript.Initial

abbrev FlaggedLexeme := Except Diagnostic (TokenKind × Nat × TokenFlags)

def nameKind (name : IdentifierName) (hash jsx : Bool) : TokenKind :=
  if hash then if jsx then .identifier else .privateIdentifier
  else match lookupWord name.value with
    | none => .identifier
    | some word => word.kind

def nameMiss (src : Source) (pos : Nat) (first : ByteStep) : Diagnostic :=
  if first.value = 0xef ∧ (matchBytes src first.next [0xbf, 0xbd]).isSome then
    ⟨.nonTextFile, 0⟩
  else ⟨.unexpectedByte, pos⟩

theorem nameMiss_nonTextFile {src : Source} {pos : Nat} {first : ByteStep}
    (hb : readByte src pos = some first) :
    nameMiss src pos first = ⟨.nonTextFile, 0⟩ ↔
      (Lexical.utf8 0xfffd).isPrefixOf (src.drop pos) = true := by
  rw [← matchBytes_suffix, show Lexical.utf8 0xfffd = [0xef, 0xbf, 0xbd] from rfl, matchBytes]
  by_cases h : first.value = 0xef
  · cases ht : matchBytes src first.next [0xbf, 0xbd] <;> simp [nameMiss, hb, h, ht]
  · simp [nameMiss, hb, h]

example : nameMiss (Lexical.utf8_text "x\ufffd") 1 ⟨0xef, 2⟩ = ⟨.nonTextFile, 0⟩ := by decide +kernel
example : nameMiss (Lexical.utf8_text "x\ufffc") 1 ⟨0xef, 2⟩ = ⟨.unexpectedByte, 1⟩ := by decide +kernel
example : nameMiss [35, 0xef, 0xbf, 0xbd] 0 ⟨35, 1⟩ = ⟨.unexpectedByte, 0⟩ := by decide +kernel

def nameLexeme (src : Source) (pos : Nat) (first : ByteStep) (jsx : Bool) : FlaggedLexeme :=
  let hash := first.value == 35
  let start := if hash then first.next else pos
  match readName src start jsx with
  | .error d => .error d
  | .ok none => .error (nameMiss src pos first)
  | .ok (some name) => .ok (nameKind name hash jsx, name.span.stop, ⟨name.fixed, name.braced⟩)

theorem nameKind_word (name : IdentifierName) (hash jsx : Bool) :
    (nameKind name hash jsx).word = if hash then none else lookupWord name.value := by
  have hi : TokenKind.identifier.word = none := by decide +kernel
  have hp : TokenKind.privateIdentifier.word = none := by decide +kernel
  unfold nameKind
  split
  · split <;> assumption
  split
  next hw => exact hi.trans hw.symm
  next word hw => exact (Word.kind_word (lookupWord_iff.mp hw).1).trans hw.symm

theorem nameKind_ne_eof (name : IdentifierName) (hash jsx : Bool) :
    nameKind name hash jsx ≠ .eof := by
  unfold nameKind
  split
  · split <;> decide
  split
  · decide
  next word hw => exact Word.kind_ne_eof (lookupWord_iff.mp hw).1

theorem nameLexeme_valid {src : Source} {pos stop : Nat} {first : ByteStep} {jsx : Bool}
    {kind : TokenKind} {flags : TokenFlags} (hp : pos < first.next)
    (h : nameLexeme src pos first jsx = .ok (kind, stop, flags)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold nameLexeme at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  next name hn =>
    cases h
    obtain ⟨_, hl, hh, _⟩ := readName_valid hn
    refine ⟨nameKind_ne_eof _ _ _, Nat.lt_of_le_of_lt ?_ hl, hh⟩
    split
    · exact Nat.le_of_lt hp
    · exact Nat.le_refl _

theorem nameLexeme_private {src : Source} {pos : Nat} {first : ByteStep}
    (hb : readByte src pos = some first) (hh : first.value = 35) :
    nameLexeme src pos first false =
      match privateIdentifier src pos with
      | .error d => .error d
      | .ok none => .error ⟨.unexpectedByte, pos⟩
      | .ok (some name) => .ok (.privateIdentifier, name.span.stop, ⟨name.fixed, name.braced⟩) := by
  have hm : matchBytes src pos [35] = some first.next := by simp [matchBytes, hb, hh]
  have he : nameMiss src pos first = ⟨.unexpectedByte, pos⟩ := by simp [nameMiss, hh]
  simp only [nameLexeme, hh, he, beq_self_eq_true, ite_true, privateIdentifier, hm, identifierName]
  cases readName src first.next false with
  | error => rfl
  | ok opt => cases opt <;> rfl

private def probe (text : String) (pos : Nat) (jsx : Bool) : FlaggedLexeme :=
  let src := Lexical.utf8_text text
  match readByte src pos with
  | some first => nameLexeme src pos first jsx
  | none => .error ⟨.invalidPosition, pos⟩

example : probe "#if-x" 0 false = .ok (.privateIdentifier, 3, .plain) := by with_unfolding_all rfl
example : probe "#if-x" 0 true = .ok (.identifier, 5, .plain) := by with_unfolding_all rfl
example : probe "x#1" 1 true = .error ⟨.unexpectedByte, 1⟩ := by with_unfolding_all rfl
example : probe "x#\\u0069f" 1 false = .ok (.privateIdentifier, 9, ⟨true, false⟩) := by with_unfolding_all rfl
example : probe "\\u0061\\u{73}" 0 false = .ok (.kwAs, 12, ⟨true, true⟩) := by with_unfolding_all rfl
example : probe "𐐀\\u{69}f" 4 true = .ok (.kwIf, 11, ⟨false, true⟩) := by with_unfolding_all rfl
example : probe "\\u0069z\\u{66}" 0 false = .ok (.identifier, 13, ⟨true, true⟩) := by with_unfolding_all rfl

private def issue (text : String) (pos : Nat) (jsx : Bool) : Option Diagnostic :=
  match probe text pos jsx with
  | .error d => some d
  | .ok _ => none

example : issue "x\ufffd" 1 false = some ⟨.nonTextFile, 0⟩ := by decide +kernel
example : issue "π\ufffd" 2 true = some ⟨.nonTextFile, 0⟩ := by decide +kernel
example : issue "x#\ufffd" 1 false = some ⟨.unexpectedByte, 1⟩ := by decide +kernel
example : issue "x\\uFFFD" 1 false = some ⟨.unexpectedByte, 1⟩ := by decide +kernel

end Spec.TypeScript.Initial
