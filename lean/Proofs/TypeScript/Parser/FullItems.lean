import Proofs.TypeScript.Parser.FullPost

namespace seedbed_typescript.parser.full

open Spec.TypeScript

abbrev Resolved (src : Source) (s : Parser) (ids : List NodeId) (vs : List Full.Node) : Prop :=
  resolveMany (decode src s.nodes.val) ids = some vs

def ItemsRel (src : Source) (s : Parser) (items : Items) (v : Initial.Items Full.Node)
    (stop : Nat) : Prop :=
  stop = items.span.stop.val ∧ resolveItems src (decode src s.nodes.val) items = some v

abbrev ItemsPost (src : Source) := Post (ItemsRel src)

structure DelimitedRel (src : Source) (s : Parser) (span : text.Span) (items : Items)
    (v : Full.Delimited) (stop : Nat) : Prop where
  cursor : stop = span.stop.val
  outer : v.span = specSpan span
  lo : span.start.val ≤ items.span.start.val
  hi : items.span.stop.val ≤ span.stop.val
  bound : span.stop.val ≤ src.length
  inner : ItemsRel src s items v.items items.span.stop.val

variable {src : Source} {s t : Parser} {ids : List NodeId} {vs : List Full.Node}
  {items : Items} {v : Initial.Items Full.Node} {stop : Nat}

theorem Resolved.grow (h : Resolved src s ids vs) (hp : s.nodes.val <+: t.nodes.val) :
    Resolved src t ids vs := by
  unfold Resolved resolveMany at h ⊢
  induction ids generalizing vs with
  | nil => exact h
  | cons i ids ih =>
    rw [List.mapM_cons] at h ⊢
    cases hi : resolve (decode src s.nodes.val) i with
    | none => simp [hi] at h
    | some child =>
      have hv : Means src s i child := hi
      rw [resolve_prefix src hp hv.lt, hi]
      cases ht : ids.mapM (resolve (decode src s.nodes.val)) with
      | none => simp [hi, ht] at h
      | some rest =>
        simp [hi, ht] at h
        simpa [ih ht] using h

theorem Resolved.push {id : NodeId} {child : Full.Node}
    (h : Resolved src s ids vs) (hv : Means src s id child) :
    Resolved src s (ids ++ [id]) (vs ++ [child]) := by
  unfold Resolved resolveMany at h ⊢
  unfold Means at hv
  simp [List.mapM_append, h, hv]

theorem Resolved.toItems (h : Resolved src s items.values.val vs)
    (lo : items.span.start.val ≤ items.span.stop.val) (hi : items.span.stop.val ≤ src.length) :
    ItemsRel src s items ⟨specSpan items.span, vs, items.trailing_comma⟩ items.span.stop.val := by
  refine ⟨rfl, ?_⟩
  rw [resolveItems, ite_eq_left (And.intro lo hi), h]
  rfl

private theorem resolveItems_parts {table : Table} (h : resolveItems src table items = some v) :
    (items.span.start.val ≤ items.span.stop.val ∧ items.span.stop.val ≤ src.length) ∧
      v.span = specSpan items.span ∧ v.trailingComma = items.trailing_comma ∧
      resolveMany table items.values.val = some v.values := by
  unfold resolveItems at h
  split at h
  next hb =>
    obtain ⟨_, values, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hb, rfl, rfl, values⟩
  · contradiction

theorem ItemsRel.bounds (h : ItemsRel src s items v stop) :
    items.span.start.val ≤ items.span.stop.val ∧ items.span.stop.val ≤ src.length :=
  (resolveItems_parts h.2).1

theorem ItemsRel.span (h : ItemsRel src s items v stop) : v.span = specSpan items.span :=
  (resolveItems_parts h.2).2.1

theorem ItemsRel.grow (h : ItemsRel src s items v stop) (hp : s.nodes.val <+: t.nodes.val) :
    ItemsRel src t items v stop := by
  obtain ⟨hb, span, trailing, values⟩ := resolveItems_parts h.2
  refine ⟨h.1, ?_⟩
  rw [resolveItems, ite_eq_left hb, Resolved.grow values hp, ← span, ← trailing]
  rfl

theorem DelimitedRel.bounds {span : text.Span} {value : Full.Delimited}
    (h : DelimitedRel src s span items value stop) :
    span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.length :=
  ⟨h.lo.trans (h.inner.bounds.1.trans h.hi), h.bound⟩

theorem resolveOptionalItems_grow {xs : Option Items} {values : Option (Initial.Items Full.Node)}
    (hm : resolveOptionalItems src (decode src s.nodes.val) xs = some values)
    (hp : s.nodes.val <+: t.nodes.val) :
    resolveOptionalItems src (decode src t.nodes.val) xs = some values := by
  cases xs with
  | none => exact hm
  | some items =>
    rw [resolveOptionalItems] at hm ⊢
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    have rel : ItemsRel src s items v items.span.stop.val := ⟨rfl, hv⟩
    rw [(rel.grow hp).2]
    rfl

theorem DelimitedRel.grow {span : text.Span} {value : Full.Delimited}
    (h : DelimitedRel src s span items value stop) (hp : s.nodes.val <+: t.nodes.val) :
    DelimitedRel src t span items value stop :=
  ⟨h.cursor, h.outer, h.lo, h.hi, h.bound, h.inner.grow hp⟩

private theorem resolveMany_children {table : Table} (h : resolveMany table ids = some vs) :
    ids.length = vs.length ∧ ∀ k : Nat, ids[k]?.bind (resolve table) = vs[k]? := by
  unfold resolveMany at h
  induction ids generalizing vs with
  | nil =>
    simp at h
    subst vs
    simp
  | cons i ids ih =>
    rw [List.mapM_cons] at h
    cases he : resolve table i with
    | none => simp [he] at h
    | some child =>
      cases ht : ids.mapM (resolve table) with
      | none => simp [he, ht] at h
      | some rest =>
        simp [he, ht] at h
        subst vs
        obtain ⟨hl, hh⟩ := ih ht
        refine ⟨by simp [hl], ?_⟩
        intro k
        cases k <;> simp [he, hh]

theorem resolveItems_children {parent : NodeId}
    (h : resolveItems src (decode src (s.nodes.val.take parent.val)) items = some v) :
    v.span = specSpan items.span ∧ v.trailingComma = items.trailing_comma ∧
      items.values.val.length = v.values.length ∧
      ∀ k : Nat, ∀ j, items.values.val[k]? = some j →
        ∃ w, v.values[k]? = some w ∧ j.val < parent.val ∧ Means src s j w := by
  obtain ⟨_, span, trailing, values⟩ := resolveItems_parts h
  obtain ⟨hl, hk⟩ := resolveMany_children values
  refine ⟨span, trailing, hl, ?_⟩
  intro k j hj
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hv : k < v.values.length := hl ▸ hi
  refine ⟨v.values[k], List.getElem?_eq_getElem hv, resolve_child ?_⟩
  simpa [hj, List.getElem?_eq_getElem hv] using hk k

end seedbed_typescript.parser.full
