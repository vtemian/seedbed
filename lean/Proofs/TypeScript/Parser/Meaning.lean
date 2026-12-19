import Proofs.TypeScript.Parser.Decode
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

private def record (src : Source) (t : Table) (n : tree.Node) : Table :=
  t ++ [decodeNode src t n]

def decode (src : Source) (xs : List tree.Node) : Table :=
  xs.foldl (record src) []

def Means (src : Source) (a : tree.Arena) (i : tree.NodeId) (v : Initial.Node) : Prop :=
  resolve (decode src a.nodes.val) i = some v

variable {src : Source} {xs ys : List tree.Node} {a b : tree.Arena}
  {i : tree.NodeId} {v : Initial.Node}

private theorem record_all (src : Source) (xs : List tree.Node) (t : Table) :
    t <+: xs.foldl (record src) t ∧
      (xs.foldl (record src) t).length = t.length + xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hp, hl⟩ := ih (record src t n)
    refine ⟨(List.prefix_append t [decodeNode src t n]).trans hp, ?_⟩
    rw [List.foldl_cons, hl]
    simp [record, Nat.add_assoc, Nat.add_comm 1]

@[simp]
theorem decode_length (src : Source) (xs : List tree.Node) :
    (decode src xs).length = xs.length := by
  simpa [decode] using (record_all src xs []).2

theorem decode_prefix (src : Source) (h : xs <+: ys) : decode src xs <+: decode src ys := by
  obtain ⟨rest, rfl⟩ := h
  unfold decode
  rw [List.foldl_append]
  exact (record_all src rest _).1

theorem resolve_lt {t : Table} (h : resolve t i = some v) : i.val < t.length := by
  apply Nat.lt_of_not_ge
  intro hn
  simp [resolve, List.getElem?_eq_none hn] at h

theorem resolve_prefix (src : Source) (h : xs <+: ys) (hi : i.val < xs.length) :
    resolve (decode src ys) i = resolve (decode src xs) i := by
  obtain ⟨rest, he⟩ := decode_prefix src h
  rw [← he, resolve, List.getElem?_append_left (by simpa using hi)]
  rfl

theorem resolve_option_grow {id : Option tree.NodeId} {v : Option Initial.Node}
    (h : id.mapM (resolve (decode src xs)) = some v) (hp : xs <+: ys) :
    id.mapM (resolve (decode src ys)) = some v := by
  cases id with
  | none => exact h
  | some id =>
    cases he : resolve (decode src xs) id with
    | none => simp [he] at h
    | some n =>
      have hi : id.val < xs.length := by simpa using resolve_lt he
      simpa only [Option.mapM_some, resolve_prefix src hp hi] using h

theorem resolve_push (src : Source) (n : tree.Node) (hi : i.val = xs.length) :
    resolve (decode src (xs ++ [n])) i = decodeNode src (decode src xs) n := by
  have hs : decode src (xs ++ [n]) = decode src xs ++ [decodeNode src (decode src xs) n] := by
    simp [decode, record, List.foldl_append]
  rw [hs, resolve, List.getElem?_append_right (by simp [hi])]
  simp [hi]

theorem Means.lt (h : Means src a i v) : i.val < a.nodes.val.length := by
  simpa using resolve_lt h

theorem Means.grow (h : Means src a i v) (hp : a.nodes.val <+: b.nodes.val) :
    Means src b i v := by
  rw [Means, resolve_prefix src hp h.lt]
  exact h

theorem Means.lookup (h : Means src a i v) :
    ∃ n, a.nodes.val[i.val]? = some n ∧
      decodeNode src (decode src (a.nodes.val.take i.val)) n = some v := by
  have hi := h.lt
  refine ⟨a.nodes.val[i.val], List.getElem?_eq_getElem hi, ?_⟩
  have hp : a.nodes.val.take i.val ++ [a.nodes.val[i.val]] <+: a.nodes.val := by
    refine ⟨a.nodes.val.drop (i.val + 1), ?_⟩
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have hl : i.val = (a.nodes.val.take i.val).length := by
    simp [Nat.min_eq_left hi.le]
  rw [← resolve_push src _ hl, ← resolve_prefix src hp (by simpa using hi)]
  exact h

theorem resolve_child {parent : tree.NodeId}
    (h : resolve (decode src (a.nodes.val.take parent.val)) i = some v) :
    i.val < parent.val ∧ Means src a i v := by
  have hi : i.val < (a.nodes.val.take parent.val).length := by simpa using resolve_lt h
  refine ⟨Nat.lt_of_lt_of_le hi (List.length_take_le ..), ?_⟩
  rw [Means, resolve_prefix src (List.take_prefix ..) hi]
  exact h

private theorem resolve_list {ids : List tree.NodeId} {vs : List Initial.Node} {t : Table}
    (h : ids.mapM (resolve t) = some vs) :
    ids.length = vs.length ∧ ∀ k : Nat, ids[k]?.bind (resolve t) = vs[k]? := by
  induction ids generalizing vs with
  | nil =>
    simp at h
    subst vs
    simp
  | cons i ids ih =>
    rw [List.mapM_cons] at h
    cases he : resolve t i with
    | none => simp [he] at h
    | some v =>
      cases ht : ids.mapM (resolve t) with
      | none => simp [he, ht] at h
      | some rest =>
        simp [he, ht] at h
        subst vs
        obtain ⟨hl, hh⟩ := ih ht
        refine ⟨by simp [hl], ?_⟩
        intro k
        cases k <;> simp [he, hh]

theorem decodeItems_children {parent : tree.NodeId} {items : tree.Items}
    {vs : Initial.Items Initial.Node}
    (h : decodeItems src (decode src (a.nodes.val.take parent.val)) items = some vs) :
    vs.span = specSpan items.span ∧ vs.trailingComma = items.trailing_comma ∧
      items.values.val.length = vs.values.length ∧
      ∀ k : Nat, ∀ j, items.values.val[k]? = some j →
        ∃ w, vs.values[k]? = some w ∧ j.val < parent.val ∧ Means src a j w := by
  unfold decodeItems at h
  split at h
  · obtain ⟨values, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hl, hk⟩ := resolve_list hm
    refine ⟨rfl, rfl, hl, ?_⟩
    intro k j hj
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hv : k < values.length := hl ▸ hi
    refine ⟨values[k], List.getElem?_eq_getElem hv, resolve_child ?_⟩
    simpa [hj, List.getElem?_eq_getElem hv] using hk k
  · contradiction

theorem Means.read (h : Means src a i v) :
    tree.Arena.node a i ⦃ r => ∃ n, r = some n ∧ v.span = specSpan n.span ∧
      v.span.start ≤ v.span.stop ∧ v.span.stop ≤ src.length ∧
      decodeNode src (decode src (a.nodes.val.take i.val)) n = some v ⦄ := by
  obtain ⟨n, hn, hd⟩ := h.lookup
  obtain ⟨he, hl, hh⟩ := decodeNode_span hd
  apply WP.spec_mono (tree.Arena.arena_node_spec a i)
  intro r hr
  exact ⟨n, hr.trans hn, he, hl, hh, hd⟩

theorem push_means (n : tree.Node) (h32 : U32.max < Usize.max)
    (h : decodeNode src (decode src a.nodes.val) n = some v) :
    tree.Arena.push a n ⦃ r b => a.nodes.val <+: b.nodes.val ∧
      ((r = .Err .TooLarge ∧ b = a ∧ U32.max < a.nodes.val.length) ∨
        ∃ i, r = .Ok i ∧ i.val = a.nodes.val.length ∧ i.val ≤ U32.max ∧
          b.nodes.val = a.nodes.val ++ [n] ∧ Means src b i v) ⦄ := by
  apply WP.spec_mono (tree.Arena.arena_push_spec a n h32)
  rintro ⟨r, b⟩ (⟨he, rfl, hl⟩ | ⟨i, hr, hi, hl, hb⟩)
  · exact ⟨by simp, Or.inl ⟨he, rfl, hl⟩⟩
  · refine ⟨by rw [hb]; exact List.prefix_append .., Or.inr ⟨i, hr, hi, hl, hb, ?_⟩⟩
    rw [Means, hb, resolve_push src n hi]
    exact h

end seedbed_typescript.parser
