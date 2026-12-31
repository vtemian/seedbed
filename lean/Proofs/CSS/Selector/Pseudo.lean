import Proofs.CSS.Selector.Name
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors

open Spec.CSS pseudos

def specPseudo : CssPseudo → Selector.Pseudo
  | .Ordinary => .ordinary
  | .Action => .action
  | .Forgiving => .forgiving
  | .Negation => .negation
  | .Relational => .relational
  | .Direction => .direction
  | .Language => .language
  | .NthChild => .nthChild
  | .NthType => .nthType
  | .Generated => .generated
  | .FirstLine => .firstLine
  | .FirstLetter => .firstLetter
  | .Punctuation => .punctuation
  | .Marker => .marker
  | .Element => .element
  | .SearchText => .searchText
  | .Current => .current
  | .Highlight => .highlight
  | .Backed => .backed

def rows (table : List (U128 × CssPseudo)) :=
  table.map fun row => (row.1.val, specPseudo row.2)

def Valid (rs : List (Nat × Selector.Pseudo)) : Prop :=
  rs.Pairwise (fun a b => a.1 < b.1) ∧ rs.Perm Selector.packed

theorem table_valid : Valid (rows PSEUDOS.val) := by
  constructor
  · decide +kernel
  · apply List.isPerm_iff.mp
    decide +kernel

private theorem bracket {rs : List (Nat × Selector.Pseudo)} (ht : Valid rs)
    (i : Nat) (hi : i < rs.length) {j : Nat} (hj : j < rs.length) {k : Nat} (hit : rs[j].1 = k) :
    (k < rs[i].1 → j < i) ∧ (rs[i].1 < k → i < j) := by
  rcases Nat.lt_trichotomy j i with lt | rfl | gt
  · have := List.pairwise_iff_getElem.mp ht.1 j i hj hi lt
    scalar_tac
  · scalar_tac
  · have := List.pairwise_iff_getElem.mp ht.1 i j hi hj gt
    scalar_tac

private theorem lookup_loop_spec (table : Slice (U128 × CssPseudo)) (key : U128) (low high : Usize)
    (ht : Valid (rows table.val)) (lo : low.val ≤ high.val) (hi : high.val ≤ table.length)
    (inside : ∀ i (h : i < (rows table.val).length),
      (rows table.val)[i].1 = key.val → low.val ≤ i ∧ i < high.val) :
    lookup_loop table key low high ⦃ r => r.map specPseudo = Selector.byKey key.val ⦄ := by
  have len : (rows table.val).length = table.length := by simp only [rows, List.length_map]
  unfold lookup_loop
  split
  · step as ⟨dist, hd⟩
    step as ⟨half, hh⟩
    step as ⟨mid, hm⟩
    step as ⟨entry, hp⟩
    obtain ⟨k, role⟩ := entry
    have bound : mid.val < (rows table.val).length := by scalar_tac
    have row : (rows table.val)[mid.val] = (k.val, specPseudo role) := by
      simp only [rows, List.getElem_map, ← hp]
    change (if k = key then ok (some role) else if key < k then lookup_loop table key low mid else do
      let next ← mid + 1#usize
      lookup_loop table key next high) ⦃ r => r.map specPseudo = Selector.byKey key.val ⦄
    split
    next eq =>
      subst k
      have mem : (key.val, specPseudo role) ∈ Selector.packed :=
        ht.2.mem_iff.mp (row ▸ List.getElem_mem bound)
      simp [Selector.byKey_iff.mpr mem]
    have sides := @bracket _ ht mid.val bound
    simp only [row] at sides
    split
    · apply lookup_loop_spec table key low mid ht (by scalar_tac) (by scalar_tac)
      intro j hj hit
      exact ⟨(inside j hj hit).1, (sides hj hit).1 (by scalar_tac)⟩
    · step as ⟨next, hn⟩
      apply lookup_loop_spec table key next high ht (by scalar_tac) hi
      intro j hj hit
      have := (sides hj hit).2 (by scalar_tac)
      exact ⟨by scalar_tac, (inside j hj hit).2⟩
  · cases h : Selector.byKey key.val with
    | none => simp
    | some id =>
      obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp (ht.2.mem_iff.mpr (Selector.byKey_iff.mp h))
      have := inside j hj (congrArg Prod.fst hjp)
      scalar_tac
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

theorem lookup_spec (table : Slice (U128 × CssPseudo)) (key : U128) (ht : Valid (rows table.val)) :
    lookup table key ⦃ r => r.map specPseudo = Selector.byKey key.val ⦄ := by
  unfold lookup
  apply lookup_loop_spec table key 0#usize _ ht (by scalar_tac) (by simp)
  intro i hi _
  simp [rows] at hi
  simp [hi]

@[step]
theorem pseudo_role_spec (src : Slice U8) (p stop : Usize) :
    pseudo_role src p stop ⦃ r => r.map specPseudo =
      Selector.pseudoRole (specSource src) p.val stop.val ⦄ := by
  unfold pseudo_role
  simp only [lift, Std.bind_ok]
  step as ⟨key, hk⟩
  rw [← Selector.byKey_nameKey, ← hk]
  apply lookup_spec
  rw [Array.val_to_slice]
  exact table_valid

theorem pseudo_role_exact (src : Slice U8) (p stop : Usize) (role : Selector.Pseudo) :
    pseudo_role src p stop ⦃ r => r.map specPseudo = some role ↔
      Selector.Names (specSource src) p.val stop.val role ⦄ := by
  apply WP.spec_mono (pseudo_role_spec src p stop)
  intro r hr
  rw [hr, Selector.pseudoRole_iff]

end seedbed_css.selectors
