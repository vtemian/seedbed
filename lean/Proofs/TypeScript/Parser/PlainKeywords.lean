import Proofs.TypeScript.Lexical.EscapeWidth
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

theorem syntax_keywords_plain (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (t : tree.Tree) (hp : parse src mode = ok (.Ok t)) :
    ∃ root, Means (specSource src) t.arena t.root root ∧
      ∀ n ∈ root.preorder, ∀ (id : IdentifierName) (w : Word),
        identifierName (specSource src) n.span.start = .ok (some id) →
        lookupWord id.value = some w → n.kind.syntaxKeyword = some w.kind →
        id.fixed = false ∧ id.braced = false := by
  have h := parse_spec src mode h32
  rw [hp, WP.spec_ok] at h
  obtain ⟨root, tr, hit, _, hm, _⟩ := h
  refine ⟨root, hm, ?_⟩
  intro n hn id w hi hw hk
  have none := List.findSome?_eq_none_iff.mp (parse_no_keyword_escape hit) n hn
  obtain ⟨mem, codes⟩ := lookupWord_iff.mp hw
  change readName _ _ false = .ok (some id) at hi
  rw [keywordEscape_of_spelling (readName_spells hi) mem codes.symm
    (readName_valid hi).1.symm hk] at none
  simpa using none

end seedbed_typescript.parser.file
