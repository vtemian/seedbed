import Spec.CSS.Spelling

namespace Spec.CSS.Selector

inductive Pseudo where
  | ordinary | action | forgiving | negation | relational | direction | language
  | nthChild | nthType | generated | firstLine | firstLetter | punctuation | marker
  | element | searchText | current | highlight | backed
  deriving DecidableEq, Repr

def codes (s : String) : List Nat := s.toList.map Char.toNat

def spellings : List (String × Pseudo) :=
  [("is", .forgiving), ("where", .forgiving), ("not", .negation), ("has", .relational),
   ("defined", .ordinary), ("dir", .direction), ("lang", .language),
   ("any-link", .ordinary), ("link", .ordinary), ("visited", .ordinary),
   ("target", .ordinary), ("scope", .ordinary), ("hover", .action), ("active", .action),
   ("focus", .action), ("focus-visible", .action), ("focus-within", .action),
   ("playing", .ordinary), ("paused", .ordinary), ("seeking", .ordinary),
   ("buffering", .ordinary), ("stalled", .ordinary), ("muted", .ordinary),
   ("volume-locked", .ordinary), ("open", .ordinary), ("popover-open", .ordinary),
   ("modal", .ordinary), ("fullscreen", .ordinary), ("picture-in-picture", .ordinary),
   ("enabled", .ordinary), ("disabled", .ordinary), ("read-only", .ordinary),
   ("read-write", .ordinary), ("placeholder-shown", .ordinary), ("autofill", .ordinary),
   ("-webkit-autofill", .ordinary), ("default", .ordinary), ("checked", .ordinary),
   ("unchecked", .ordinary), ("indeterminate", .ordinary), ("valid", .ordinary),
   ("invalid", .ordinary), ("in-range", .ordinary), ("out-of-range", .ordinary),
   ("required", .ordinary), ("optional", .ordinary), ("user-valid", .ordinary),
   ("user-invalid", .ordinary), ("root", .ordinary), ("empty", .ordinary),
   ("nth-child", .nthChild), ("nth-last-child", .nthChild), ("first-child", .ordinary),
   ("last-child", .ordinary), ("only-child", .ordinary), ("nth-of-type", .nthType),
   ("nth-last-of-type", .nthType), ("first-of-type", .ordinary), ("last-of-type", .ordinary),
   ("only-of-type", .ordinary), ("before", .generated), ("after", .generated),
   ("first-line", .firstLine), ("first-letter", .firstLetter), ("marker", .marker),
   ("prefix", .punctuation), ("suffix", .punctuation), ("selection", .element),
   ("search-text", .searchText), ("current", .current), ("target-text", .element),
   ("spelling-error", .element), ("grammar-error", .element), ("highlight", .highlight),
   ("placeholder", .element), ("file-selector-button", .backed), ("details-content", .backed)]

def entries : List (List Nat × Pseudo) := spellings.map fun (name, role) => (codes name, role)

def lookup (word : List Nat) : Option Pseudo :=
  (entries.find? fun row => row.1 == word).map Prod.snd

def Names (src : Source) (start stop : Nat) (role : Pseudo) : Prop :=
  ∃ word, (word, role) ∈ entries ∧ Spelling src start stop word

theorem inventory : entries.length = 77 ∧ (entries.map Prod.fst).Nodup ∧
    entries.all (fun e => 2 ≤ e.1.length && e.1.length ≤ 20 &&
      e.1.all (fun c => c == 45 || between 97 c 122)) = true := by decide +kernel

theorem lookup_iff {word : List Nat} {role : Pseudo} :
    lookup word = some role ↔ (word, role) ∈ entries := by
  constructor
  · intro h
    obtain ⟨⟨text, r⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have same := List.find?_some found
    have eq : text = word := beq_iff_eq.mp same
    subst text
    exact List.mem_of_find?_eq_some found
  · intro member
    have hits : entries.all (fun e => lookup e.1 == some e.2) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp hits _ member)

example : lookup (codes "has") = some .relational := by decide +kernel
example : lookup (codes "before") = some .generated := by decide +kernel
example : lookup (codes "nth-last-of-type") = some .nthType := by decide +kernel
example : lookup (codes "nth-last-child") = some .nthChild := by decide +kernel
example : lookup (codes "focus-visiblex") = none := by decide +kernel
example : lookup (codes "blank") = none := by decide +kernel

end Spec.CSS.Selector
