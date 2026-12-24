import Proofs.TypeScript.Lexical.Token
import Spec.TypeScript.Lexical.WordKey
import Spec.TypeScript.Lexical.KeywordToken
open Aeneas Aeneas.Std

namespace seedbed_typescript.scanner.keyword

open Spec.TypeScript

abbrev Entry := U64 × token.TokenKind × WordClass
abbrev Row := Nat × TokenKind × Spec.TypeScript.WordClass

def specClass : WordClass → Spec.TypeScript.WordClass
  | .Reserved => .reserved
  | .FutureReserved => .futureReserved
  | .Contextual => .contextual

def specPair (p : token.TokenKind × WordClass) : TokenKind × Spec.TypeScript.WordClass :=
  (specTokenKind p.1, specClass p.2)

def wordPair (w : Word) := (w.kind, w.category)

def rows (table : List Entry) : List Row := table.map fun e => (e.1.val, specPair e.2)

def ValidTable (rs : List Row) : Prop :=
  rs.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ key p, (key, p) ∈ rs ↔ (lookupWordKey key).map wordPair = some p

theorem words_valid : ValidTable (rows words.WORDS.val) := by
  constructor
  · decide +kernel
  · have h : (rows words.WORDS.val).Perm (wordTable.map fun w => (wordKey w.codes, wordPair w)) := by
      apply List.isPerm_iff.mp
      decide +kernel
    intro key p
    rw [h.mem_iff]
    simp only [List.mem_map, Prod.mk.injEq, Option.map_eq_some_iff, lookupWordKey_iff, and_assoc]

end seedbed_typescript.scanner.keyword
