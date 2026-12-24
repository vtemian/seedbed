import Proofs.TypeScript.Lexical.WordTable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.keyword

open Spec.TypeScript

private theorem ValidTable.bracket {rs : List Row} (t : ValidTable rs)
    (key i : Nat) (hi : i < rs.length) (j : Nat) (hj : j < rs.length) (hit : rs[j].1 = key) :
    (key < rs[i].1 → j < i) ∧ (rs[i].1 < key → i < j) := by
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · have := List.pairwise_iff_getElem.mp t.1 j i hj hi h
    scalar_tac
  · scalar_tac
  · have := List.pairwise_iff_getElem.mp t.1 i j hi hj h
    scalar_tac

private theorem lookup_loop_spec (table : Slice Entry) (key : U64) (low high : Usize)
    (ht : ValidTable (rows table.val)) (h1 : low.val ≤ high.val) (h2 : high.val ≤ table.length)
    (inside : ∀ i (hi : i < (rows table.val).length),
      (rows table.val)[i].1 = key.val → low.val ≤ i ∧ i < high.val) :
    lookup_loop table key low high ⦃ r => r.map specPair = (lookupWordKey key.val).map wordPair ⦄ := by
  have hlen : (rows table.val).length = table.length := by simp only [rows, List.length_map]
  unfold lookup_loop
  split
  · step as ⟨dist, hd⟩
    step as ⟨half, hh⟩
    step as ⟨mid, hm⟩
    step as ⟨k, kind, category, hp⟩
    have hml : mid.val < (rows table.val).length := by scalar_tac
    have hpm : (rows table.val)[mid.val] = (k.val, specPair (kind, category)) := by
      simp only [rows, List.getElem_map, ← hp]
    split
    next he =>
      subst k
      simp only [WP.spec_ok, Option.map_some]
      exact ((ht.2 _ _).mp (hpm ▸ List.getElem_mem hml)).symm
    have bound := ht.bracket key.val mid.val hml
    simp only [hpm] at bound
    split
    · apply lookup_loop_spec table key low mid ht (by scalar_tac) (by scalar_tac)
      intro j hj hit
      exact ⟨(inside j hj hit).1, (bound j hj hit).1 (by scalar_tac)⟩
    · step as ⟨low1, hl1⟩
      apply lookup_loop_spec table key low1 high ht (by scalar_tac) h2
      intro j hj hit
      have := (bound j hj hit).2 (by scalar_tac)
      exact ⟨by scalar_tac, (inside j hj hit).2⟩
  · simp only [WP.spec_ok, Option.map_none]
    cases he : (lookupWordKey key.val).map wordPair with
    | none => rfl
    | some p =>
      obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp ((ht.2 _ _).mpr he)
      have := inside j hj (congrArg Prod.fst hjp)
      scalar_tac
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

private theorem lookup_spec (table : Slice Entry) (key : U64) (ht : ValidTable (rows table.val)) :
    lookup table key ⦃ r => r.map specPair = (lookupWordKey key.val).map wordPair ⦄ := by
  unfold lookup
  apply lookup_loop_spec table key 0#usize _ ht (by scalar_tac) (by simp)
  intro i hi _
  simp [rows] at hi
  simp [hi]

@[step]
theorem lookup_word_spec (key : U64) :
    lookup_word key ⦃ r => r.map specPair = (lookupWordKey key.val).map wordPair ⦄ := by
  unfold lookup_word
  split
  · subst key
    have h : lookupWordKey 0 = none := by
      apply List.find?_eq_none.mpr
      exact fun _ hw he => wordTable_nonzero hw (beq_iff_eq.mp he)
    simp [h]
  · simp only [lift, Std.bind_ok]
    apply lookup_spec
    rw [Array.val_to_slice]
    exact words_valid

end seedbed_typescript.scanner.keyword
