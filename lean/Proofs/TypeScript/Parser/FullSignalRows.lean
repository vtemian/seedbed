import Proofs.TypeScript.Parser.FullSignalValid
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

def InspectSpec : Prop :=
  ∀ {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId} {n : full.Node}
    {v : Full.Node}, Valid (specSource src) out t table →
    decodeNode (specSource src) table n = some v → resolve out id = some v →
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄

def InspectTotal : Prop :=
  ∀ (src : Slice U8) (t : Table) (id : NodeId) (n : full.Node),
    inspect src t id n ⦃ _ => True ⦄

variable {src : Slice U8} {t : Table} {out : full.Table}
  {xs : List full.Node} {rows : alloc.vec.Vec Stored} {row : Stored} {n : full.Node} {i j : Usize}

private theorem push_row (h : Valid (specSource src) out t (decode (specSource src) xs))
    (size : t.entries.val.length = xs.length) (entry : rows.val = t.entries.val ++ [row])
    (good : ∀ v, decodeNode (specSource src) (decode (specSource src) xs) n = some v →
      row.restore.view out = Full.FileSignal.inspect (specSource src) v) :
    Valid (specSource src) out ⟨rows⟩ (decode (specSource src) (xs ++ [n])) := by
  intro id v hit
  by_cases inside : id.val < xs.length
  · rw [resolve_prefix _ (List.prefix_append xs [n]) inside] at hit
    have lt : id.val < t.entries.val.length := by rw [size]; exact inside
    simpa only [lookup, entry, List.getElem?_append_left lt] using h id v hit
  · have bound : id.val < xs.length + 1 := by simpa using resolve_lt hit
    have eq := Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt inside)
    rw [resolve_push _ n eq] at hit
    have index := eq.trans size.symm
    simp only [lookup, entry, index, List.getElem?_append_right (Nat.le_refl t.entries.val.length)]
    simpa using! good v hit

structure Ready (src : Slice U8) (nodes : List full.Node) (t : Table) (i : Usize) : Prop where
  size : t.entries.val.length = i.val
  bound : i.val ≤ nodes.length
  valid : Valid (specSource src) (decode (specSource src) nodes) t
    (decode (specSource src) (nodes.take i.val))

theorem Ready.initial (src : Slice U8) (nodes : List full.Node) :
    Ready src nodes ⟨alloc.vec.Vec.new Stored⟩ 0#usize := by
  refine ⟨rfl, Nat.zero_le _, ?_⟩
  intro id v hit
  have bad := resolve_lt hit
  simp at bad

theorem Ready.advance (h : Ready src xs t i) (hi : i.val < xs.length)
    (next : j.val = i.val + 1) (entry : rows.val = t.entries.val ++ [row])
    (good : ∀ v, decodeNode (specSource src) (decode (specSource src) (xs.take i.val)) xs[i.val] =
      some v → row.restore.view (decode (specSource src) xs) = Full.FileSignal.inspect (specSource src) v) :
    Ready src xs ⟨rows⟩ j := by
  constructor
  · dsimp only
    rw [entry, List.length_append, List.length_singleton, h.size, next]
  · rw [next]; exact hi
  · rw [next, List.take_add_one, List.getElem?_eq_getElem hi]
    refine push_row h.valid ?_ entry good
    rw [h.size, List.length_take, Nat.min_eq_left hi.le]

theorem Ready.done (h : Ready src xs t i) (hi : xs.length ≤ i.val) :
    Valid (specSource src) (decode (specSource src) xs) t (decode (specSource src) xs) := by
  have p := h.valid
  rw [List.take_of_length_le hi] at p
  exact p

theorem Ready.next (h : Ready src xs t i) (hi : i.val < xs.length)
    (sound : InspectSpec) (total : InspectTotal) :
    inspect src t i xs[i.val] ⦃ r => ∀ v,
      decodeNode (specSource src) (decode (specSource src) (xs.take i.val)) xs[i.val] = some v →
        r.view (decode (specSource src) xs) = Full.FileSignal.inspect (specSource src) v ⦄ := by
  cases hd : decodeNode (specSource src) (decode (specSource src) (xs.take i.val)) xs[i.val] with
  | none => exact WP.spec_mono (total _ _ _ _) (by intro r _ v bad; cases bad)
  | some v =>
    have hp : xs.take i.val ++ [xs[i.val]] <+: xs := by
      refine ⟨xs.drop (i.val + 1), ?_⟩
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
        List.take_append_drop]
    have found : resolve (decode (specSource src) xs) i = some v := by
      rw [resolve_prefix _ hp (by simp [hi]),
        resolve_push _ _ (by simp [Nat.min_eq_left hi.le])]
      exact hd
    apply WP.spec_mono (sound h.valid hd found)
    rintro r ok _ eq
    cases eq
    exact ok

end seedbed_typescript.parser.full.file_module
