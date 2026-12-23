import Proofs.TypeScript.Parser.FullNamesTable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {xs ys : List full.Node}
  {rows : alloc.vec.Vec Summary} {row : Summary} {n : full.Node}

theorem Valid.before (base : Usize) (xs : List full.Node) (hi : xs.length ≤ base.val) :
    Valid ⟨base, alloc.vec.Vec.new Summary⟩ (decode src xs) := by
  intro i v hit
  have inside : i.val < xs.length := by simpa using resolve_lt hit
  have early := Nat.lt_of_lt_of_le inside hi
  refine ⟨⟨.Earlier, .Earlier⟩, ?_, ?_⟩
  · rw [get_eq]
    simp [lookup, early]
  · have positive := Nat.lt_of_le_of_lt (Nat.zero_le _) early
    exact ⟨positive, positive⟩

theorem Valid.shrink (h : Valid t (decode src ys)) (hp : xs <+: ys) :
    Valid t (decode src xs) := by
  intro i v hit
  have inside : i.val < xs.length := by simpa using resolve_lt hit
  exact h i v (by rw [resolve_prefix src hp inside]; exact hit)

private theorem get_prior (entry : rows.val = t.entries.val ++ [row]) (i : NodeId)
    (lt : i.val < t.base.val + t.entries.val.length) :
    Table.get ⟨t.base, rows⟩ i = t.get i := by
  rw [get_eq, get_eq]
  by_cases early : i.val < t.base.val
  · simp [lookup, early]
  have inside : i.val - t.base.val < t.entries.val.length := by scalar_tac
  simp only [lookup, ite_eq_right early, entry, List.getElem?_append_left inside]

private theorem get_last (entry : rows.val = t.entries.val ++ [row]) (i : NodeId)
    (atEnd : i.val = t.base.val + t.entries.val.length) :
    Table.get ⟨t.base, rows⟩ i = ok row := by
  have late : ¬ i.val < t.base.val := by scalar_tac
  have index : i.val - t.base.val = t.entries.val.length := by scalar_tac
  rw [get_eq]
  simp only [lookup, ite_eq_right late, index, entry,
    List.getElem?_append_right (Nat.le_refl t.entries.val.length)]
  simp

theorem Valid.push (h : Valid t (decode src xs))
    (size : t.base.val + t.entries.val.length = xs.length)
    (entry : rows.val = t.entries.val ++ [row])
    (good : ∀ v, decodeNode src (decode src xs) n = some v → Matches t.base.val row v) :
    Valid ⟨t.base, rows⟩ (decode src (xs ++ [n])) := by
  intro i v hit
  by_cases inside : i.val < xs.length
  · rw [resolve_prefix src (List.prefix_append xs [n]) inside] at hit
    obtain ⟨s, found, result⟩ := h i v hit
    exact ⟨s, (get_prior entry i (size.symm ▸ inside)).trans found, result⟩
  · have bound : i.val < xs.length + 1 := by simpa using resolve_lt hit
    have eq := Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt inside)
    rw [resolve_push src n eq] at hit
    exact ⟨row, get_last entry i (eq.trans size.symm), good v hit⟩

structure Ready (src : Source) (nodes : List full.Node) (t : Table) (i : Usize) : Prop where
  size : t.base.val + t.entries.val.length = i.val
  valid : Valid t (decode src (nodes.take i.val))

variable {i j : Usize}

theorem Ready.initial (src : Source) (xs : List full.Node) (base : Usize) :
    Ready src xs ⟨base, alloc.vec.Vec.new Summary⟩ base :=
  ⟨rfl, Valid.before base _ (List.length_take_le ..)⟩

theorem Ready.prefix (h : Ready src xs t i) (root : NodeId) (done : root.val ≤ i.val) :
    Valid t (decode src (xs.take root.val)) := by
  apply h.valid.shrink
  have hp : (xs.take i.val).take root.val <+: xs.take i.val := List.take_prefix ..
  rw [List.take_take, Nat.min_eq_left done] at hp
  exact hp

theorem Ready.advance (h : Ready src xs t i) (hi : i.val < xs.length)
    (next : j.val = i.val + 1) (entry : rows.val = t.entries.val ++ [row])
    (good : ∀ v, decodeNode src (decode src (xs.take i.val)) xs[i.val] = some v →
      Matches t.base.val row v) : Ready src xs ⟨t.base, rows⟩ j := by
  constructor
  · dsimp only
    rw [entry, List.length_append, List.length_singleton, ← Nat.add_assoc, h.size, next]
  · rw [next, List.take_add_one, List.getElem?_eq_getElem hi]
    refine h.valid.push ?_ entry good
    rw [h.size, List.length_take, Nat.min_eq_left hi.le]

end seedbed_typescript.parser.full.names
