import Proofs.TypeScript.Lexical.Spelling
import Spec.TypeScript.KeywordEscape

namespace Spec.TypeScript

private theorem ascii_suffix {src : Source} {pos value next : Nat}
    (h : sourceCharacter src pos = .scalar value next) (hv : value < 128) :
    src.drop pos = value :: src.drop next := by
  obtain ⟨_, ⟨rest, hr⟩, hn⟩ := sourceCharacter_scalar.mp h
  have hu : Lexical.utf8 value = [value] := by simp [Lexical.utf8, hv]
  rw [hu] at hr hn
  rw [hn, ← List.drop_drop, ← hr]
  rfl

theorem Spells.escape_width {src : Source} {pos stop : Nat} {us : List IdentifierUnit}
    (h : Spells src pos stop us) (hv : ∀ u ∈ us, u.value < 128) :
    hasEscape src pos us.length =
      (us.any (fun u => u.escape == some .fixed) || us.any (fun u => u.escape == some .braced)) := by
  induction h with
  | nil => rfl
  | @cons p stop u us hr _ _ ih =>
    have hu := (replayUnit_some.mp hr).2.2
    cases hf : u.escape with
    | none =>
      rw [hf] at hu
      obtain ⟨hne, hs⟩ := hu
      obtain ⟨hc, ht⟩ := List.forall_mem_cons.mp hv
      simpa [hasEscape, ascii_suffix hs hc, List.contains_cons, hne.symm, hf] using ih ht
    | some form =>
      rw [hf] at hu
      obtain ⟨_, hh, _⟩ := Option.bind_eq_some_iff.mp hu
      have hs := ascii_suffix (escapeHead_slash hh) (by decide)
      cases form <;> simp [hasEscape, hs, hf]

theorem Spells.hasEscape_word {src : Source} {id : IdentifierName} {w : Word}
    (h : Spells src id.span.start id.span.stop id.units) (hw : w ∈ wordTable)
    (hv : id.value = w.codes) :
    hasEscape src id.span.start w.codes.length = (id.fixed || id.braced) := by
  rw [← hv, IdentifierName.value, List.length_map]
  apply h.escape_width
  intro u hu
  have hc : u.value ∈ w.codes := by rw [← hv]; exact List.mem_map_of_mem hu
  have ha := List.all_eq_true.mp wordTable_valid.2.2 w hw
  have hb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 _ hc
  exact Nat.lt_of_le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2) (by decide)

theorem Initial.keywordEscape_of_spelling {src : Source} {id : IdentifierName} {w : Word}
    {n : Initial.Node} (h : Spells src id.span.start id.span.stop id.units) (hw : w ∈ wordTable)
    (hv : id.value = w.codes) (hs : n.span.start = id.span.start) (hk : n.kind.syntaxKeyword = some w.kind) :
    Initial.keywordEscape src n = if id.fixed || id.braced then some n.span.start else none := by
  simp [Initial.keywordEscape, Initial.Shape.keywordWidth, hk, hs, Word.kind_word hw,
    h.hasEscape_word hw hv]

end Spec.TypeScript
