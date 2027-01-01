import Spec.PHP.Full.Labels

namespace Spec.PHP.Full.Keyword

def lower (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

def bytes (s : String) : Source := s.toList.map Char.toNat

def spellings : List (String × Nat) :=
  [("include", 272), ("include_once", 273), ("eval", 274), ("require", 275),
   ("require_once", 276), ("or", 277), ("xor", 278), ("and", 279), ("print", 280),
   ("yield", 281), ("instanceof", 283), ("new", 284), ("clone", 285), ("exit", 286),
   ("if", 287), ("elseif", 288), ("else", 289), ("endif", 290), ("echo", 291), ("do", 292),
   ("while", 293), ("endwhile", 294), ("for", 295), ("endfor", 296), ("foreach", 297),
   ("endforeach", 298), ("declare", 299), ("enddeclare", 300), ("as", 301), ("switch", 302),
   ("endswitch", 303), ("case", 304), ("default", 305), ("match", 306), ("break", 307),
   ("continue", 308), ("goto", 309), ("function", 310), ("fn", 311), ("const", 312),
   ("return", 313), ("try", 314), ("catch", 315), ("finally", 316), ("throw", 317),
   ("use", 318), ("insteadof", 319), ("global", 320), ("static", 321), ("abstract", 322),
   ("final", 323), ("private", 324), ("protected", 325), ("public", 326), ("readonly", 330),
   ("var", 331), ("unset", 332), ("isset", 333), ("empty", 334), ("__halt_compiler", 335),
   ("class", 336), ("trait", 337), ("interface", 338), ("enum", 339), ("extends", 340),
   ("implements", 341), ("namespace", 342), ("list", 343), ("array", 344), ("callable", 345),
   ("__line__", 346), ("__file__", 347), ("__dir__", 348), ("__class__", 349),
   ("__trait__", 350), ("__method__", 351), ("__function__", 352), ("__property__", 353),
   ("__namespace__", 354), ("die", 286)]

def entries : List (Source × Nat) := spellings.map fun (s, id) => (bytes s, id)

def lookup (key : Source) : Option Nat :=
  (entries.find? fun row => row.1 == key).map Prod.snd

def candidate (text : Source) : Nat := (lookup (text.map lower)).getD 262

theorem inventory :
    entries.length = 80 ∧ (entries.map Prod.fst).Nodup ∧
    entries.map Prod.snd = List.range' 272 10 ++ List.range' 283 44 ++ List.range' 330 25 ++ [286] := by
  decide +kernel

theorem entry_bounds {key : Source} {id : Nat} (h : (key, id) ∈ entries) :
    2 ≤ key.length ∧ key.length ≤ 15 ∧ 272 ≤ id ∧ id ≤ 354 ∧
      key.all (fun b => b == 95 || 97 ≤ b && b ≤ 122) := by
  have valid : entries.all (fun row =>
      2 ≤ row.1.length && row.1.length ≤ 15 && 272 ≤ row.2 && row.2 ≤ 354 &&
      row.1.all (fun b => b == 95 || 97 ≤ b && b ≤ 122)) = true := by decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp valid _ h

theorem entry_label {key : Source} {id : Nat} (h : (key, id) ∈ entries) :
    Label.read key 0 = some key.length ∧ key.map lower = key := by
  have valid : entries.all (fun row =>
      Label.read row.1 0 == some row.1.length && row.1.map lower == row.1) = true := by decide +kernel
  simpa using List.all_eq_true.mp valid _ h

theorem lookup_iff {key : Source} {id : Nat} :
    lookup key = some id ↔ (key, id) ∈ entries := by
  constructor
  · intro h
    obtain ⟨⟨text, n⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have matchKey := List.find?_some found
    have eq : text = key := beq_iff_eq.mp matchKey
    subst text
    exact List.mem_of_find?_eq_some found
  · intro member
    have hits : entries.all (fun row => lookup row.1 == some row.2) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp hits _ member)

theorem candidate_iff {text : Source} {id : Nat} (ne : id ≠ 262) :
    candidate text = id ↔ (text.map lower, id) ∈ entries := by
  rw [← lookup_iff, candidate]
  cases lookup (text.map lower) <;> simp [Ne.symm ne]

theorem label_iff {text : Source} :
    candidate text = 262 ↔ ∀ id, (text.map lower, id) ∉ entries := by
  constructor
  · intro h id mem
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 262 < 272) (entry_bounds mem).2.2.1)
    exact ne (((candidate_iff ne).mpr mem).symm.trans h)
  · intro absent
    by_cases ne : candidate text = 262
    · exact ne
    exact False.elim (absent _ ((candidate_iff ne).mp rfl))

theorem outside_width {text : Source} (h : text.length < 2 ∨ 15 < text.length) :
    candidate text = 262 := by
  apply label_iff.mpr
  intro id mem
  obtain ⟨lo, hi, _⟩ := entry_bounds mem
  rw [List.length_map] at lo hi
  exact h.elim (Nat.not_lt_of_le lo) (Nat.not_lt_of_le hi)

example : candidate (bytes "DiE") = candidate (bytes "exit") := by decide +kernel
example : candidate (bytes "iNClUDe_OnCe") = 273 := by decide +kernel
example : candidate (bytes "__PrOpErTy__") = 353 := by decide +kernel
example : candidate (bytes "__HaLt_CoMpIlEr") = 335 := by decide +kernel
example : candidate (bytes "__halt_compiler_") = 262 := by decide +kernel
example : candidate (bytes "enum") = 339 := by decide +kernel
example : candidate (bytes "from") = 262 := by decide +kernel
example : candidate (bytes "readonly2") = 262 := by decide +kernel
example : candidate [105, 102, 255] = 262 := by decide +kernel
example : candidate [127, 95, 100, 105, 114, 95, 95] = 262 := by decide +kernel

end Spec.PHP.Full.Keyword
