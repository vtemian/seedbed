import Proofs.PHP.Lookahead
import Spec.PHP.Full.PunctuationTable
open Aeneas Aeneas.Std Result

namespace seedbed_php.punctuation

open Spec.PHP Spec.PHP.Full

def specBranch (p : U16 × U8 × U16) : Punctuation.Branch :=
  ⟨p.1.val, p.2.1.val, p.2.2.val⟩

private def cell (r : U8 × U8 × U16 × U8 × U16) : Punctuation.Cell :=
  ⟨r.1.val, r.2.1.val, specBranch r.2.2⟩

def table : List Punctuation.Cell := operators.SLOTS.val.map cell

theorem table_valid : Punctuation.Valid table := by
  constructor <;> decide +kernel

theorem singles_valid :
    operators.SINGLE.val.map (fun b => Punctuation.nonzero b.val) =
      (List.range 256).map (fun n => Punctuation.entries.lookup [n]) := by
  decide +kernel

private theorem single_at (b : U8) :
    operators.SINGLE.val[b.val]?.map (fun k => Punctuation.nonzero k.val) =
      some (Punctuation.entries.lookup [b.val]) := by
  have h := congrArg (fun xs => xs[b.val]?) singles_valid
  simpa [show b.val < 256 by scalar_tac] using h

@[step]
theorem branch_spec (a b : U8) :
    branch a b ⦃ r => specBranch r = Punctuation.find table a.val b.val ⦄ := by
  unfold branch
  simp only [lift, bind_ok]
  step as ⟨x, hx⟩
  step as ⟨key, hk⟩
  step as ⟨i, hi⟩
  have index : i.val = Punctuation.slot a.val b.val := by
    simp [hi, hk, hx, Punctuation.slot]
  have lt : i.val < 74 := by rw [index]; exact Nat.mod_lt _ (by decide)
  step as ⟨r, hr⟩
  have row : table[i.val]? = some (cell r) := by
    rw [table, List.getElem?_map, List.getElem?_eq_getElem (by simpa using lt)]
    simp [hr]
  rw [Punctuation.find, ← index, row]
  obtain ⟨m, n, pair, third, triple⟩ := r
  have eq : ∀ a b : U8, a = b ↔ a.val = b.val :=
    fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  by_cases hm : m.val = a.val <;> by_cases hn : n.val = b.val <;>
    simp [eq, cell, Punctuation.empty, specBranch, hm, hn]

private theorem selected (a b : Nat) (tail : Source) (r : Punctuation.Branch) :
    r.select tail =
      if r.triple ≠ 0 ∧ byteIs (a :: b :: tail) 2 r.third then some (r.triple, 3)
      else (Punctuation.nonzero r.pair).map (fun k => (k, 2)) := by
  cases tail with
  | nil => simp [Punctuation.Branch.select, byteIs, readByte]
  | cons c rest =>
    by_cases h : r.third = c <;> by_cases he : r.triple = 0 <;>
      simp [Punctuation.Branch.select, Punctuation.Branch.extend, Punctuation.nonzero,
        byteIs, readByte, h, he]
    exact Ne.symm h

private theorem short (s : Source) (h : s.length < 2) : Punctuation.compound s = none := by
  have lt : s.length < 3 := Nat.lt_succ_of_lt h
  simp [Punctuation.compound, Punctuation.atWidth, Nat.not_le.mpr h, Nat.not_le.mpr lt]

@[step]
theorem compound_spec (src : Slice U8) (pos : Usize) :
    compound src pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      (Punctuation.compound ((specSource src).drop pos.val)).map (fun p => (p.1, pos.val + p.2)) ⦄ := by
  unfold compound
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  have drop := List.length_drop (i := pos.val) (l := specSource src)
  split
  · rw [short _ (by scalar_tac)]
    simp
  step as ⟨dist, hd⟩
  split
  · rw [short _ (by scalar_tac)]
    simp
  have hp : pos.val < (specSource src).length := by scalar_tac
  have hq : pos.val + 1 < (specSource src).length := by scalar_tac
  step as ⟨a, ha⟩
  step as ⟨next, hn⟩
  step as ⟨b, hb⟩
  step as ⟨pair, third, triple, hr⟩
  have prefixEq : (specSource src).drop pos.val =
      a.val :: b.val :: (specSource src).drop (pos.val + 2) := by
    rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hq]
    simp [specSource, ha, hb, hn]
  rw [prefixEq, ← Punctuation.select_eq table_valid, ← hr, selected, ← prefixEq]
  simp only [specBranch]
  split
  case' isTrue =>
    have nz : triple.val ≠ 0 := by scalar_tac
    step as ⟨hit, hh⟩
    simp only [← hh]
    cases hit
    case true =>
      have room := byteIs_lt hh.symm
      simp only [ite_true]
      step as ⟨stop, hs⟩
      simp [hs, nz]
    simp only [Bool.false_eq_true, and_false, ite_false]
  case' isFalse =>
    simp only [show triple.val = 0 by scalar_tac, ne_eq, not_true_eq_false, false_and, ite_false]
  all_goals
    split
    · simp [Punctuation.nonzero, show pair.val = 0 by scalar_tac]
    · step as ⟨stop, hs⟩
      simp [Punctuation.nonzero, show pair.val ≠ 0 by scalar_tac, hs]

@[step]
theorem read_punctuation_spec (src : Slice U8) (pos : Usize) :
    read_punctuation src pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Punctuation.read ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold read_punctuation Punctuation.read
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · rw [List.drop_eq_nil_of_le (by scalar_tac), WP.spec_ok]
    rfl
  have hp : pos.val < (specSource src).length := by scalar_tac
  step as ⟨o, ho⟩
  cases o with
  | some p =>
    obtain ⟨⟨k, n⟩, hit, eq⟩ := Option.map_eq_some_iff.mp ho.symm
    obtain ⟨best, ne⟩ := Punctuation.compound_hit hit
    rw [WP.spec_ok, best]
    simpa [Punctuation.resolve, ne] using eq.symm
  | none =>
    have miss := Option.map_eq_none_iff.mp ho.symm
    step as ⟨b, hb⟩
    obtain ⟨k, hk, value⟩ := Option.map_eq_some_iff.mp (single_at b)
    have one : Punctuation.atWidth ((specSource src).drop pos.val) 1 = Punctuation.nonzero k.val := by
      rw [List.drop_eq_getElem_cons hp, show (specSource src)[pos.val] = b.val by simp [specSource, hb]]
      exact value.symm
    rw [Punctuation.compound_miss miss, one]
    simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
      core.convert.num.FromUsizeU8.from_val_eq, hk]
    split
    · simp [Punctuation.nonzero, show k.val = 0 by scalar_tac]
    have nz : k.val ≠ 0 := by scalar_tac
    step as ⟨stop, hs⟩
    split
    · step as ⟨id, h⟩
      have amp : k.val = 38 := by scalar_tac
      simp [Punctuation.nonzero, Punctuation.resolve, amp, List.drop_drop, ← hs, ← h]
    · simp [Punctuation.nonzero, nz, Punctuation.resolve, show k.val ≠ 38 by scalar_tac, hs]

theorem read_punctuation_progress (src : Slice U8) (pos : Usize) :
    read_punctuation src pos ⦃ r => ∀ p, r = some p →
      pos.val < p.2.val ∧ p.2.val ≤ src.length ⦄ := by
  apply WP.spec_mono (read_punctuation_spec src pos)
  rintro _ h p rfl
  have bounds := Punctuation.progress (out := (p.1.val, p.2.val)) h.symm
  simp only [List.length_drop, specSource, List.length_map] at bounds
  scalar_tac

end seedbed_php.punctuation
