import Proofs.TypeScript.Parser.FullNamesStatus
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

def lookup (t : Table) (i : NodeId) : Summary :=
  if i.val < t.base.val then ⟨.Earlier, .Earlier⟩
  else (t.entries.val[i.val - t.base.val]?).getD ⟨.Missing, .Missing⟩

private theorem get_lookup (t : Table) (i : NodeId) :
    t.get i ⦃ r => r = lookup t i ⦄ := by
  unfold Table.get lookup
  split
  · have early : i.val < t.base.val := by scalar_tac
    simp [early, plain_eq]
  · have late : ¬ i.val < t.base.val := by scalar_tac
    rw [ite_eq_right late]
    step as ⟨j, hj⟩
    dsimp only
    split
    · have inside : j.val < t.entries.val.length := by scalar_tac
      step as ⟨row, hr⟩
      rw [← hj, List.getElem?_eq_getElem inside, hr] <;> rfl
    · have outside : t.entries.val.length ≤ j.val := by scalar_tac
      rw [← hj, List.getElem?_eq_none outside]
      simp [plain_eq]

theorem get_eq (t : Table) (i : NodeId) : t.get i = ok (lookup t i) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (get_lookup t i)
  exact eq

theorem get_total (t : Table) (i : NodeId) : t.get i ⦃ _ => True ⦄ := by
  simp [get_eq]

theorem child_total (t : Table) (i : NodeId) : t.child i ⦃ _ => True ⦄ := by
  simp [Table.child, get_eq]

theorem optional_total (t : Table) (i : Option NodeId) : t.optional i ⦃ _ => True ⦄ := by
  cases i with
  | none => exact (WP.spec_ok _).mpr trivial
  | some i => exact child_total t i

variable {src : Source} {table : full.Table} {i : NodeId} {v : Full.Node}

theorem get_spec (t : Table) (h : Valid t table) (hi : resolve table i = some v) :
    t.get i ⦃ s => Matches t.base.val s v ⦄ := by
  obtain ⟨_, eq, good⟩ := h i v hi
  rw [eq, WP.spec_ok]
  exact good

theorem child_spec (t : Table) (h : Valid t table) (hi : resolve table i = some v) :
    t.child i ⦃ r => Agrees t.base.val r v.completeNames ⦄ := by
  obtain ⟨_, eq, good⟩ := h i v hi
  rw [Table.child, eq, Std.bind_ok, WP.spec_ok]
  exact good.1

theorem optional_spec (t : Table) (h : Valid t table) {id : Option NodeId} {x : Option Full.Node}
    (hi : resolveOptional table id = some x) :
    t.optional id ⦃ r => Agrees t.base.val r (x.toList.all Full.Node.completeNames) ⦄ := by
  cases id with
  | none =>
    cases hi
    rw [Table.optional, WP.spec_ok]
    rfl
  | some id =>
    obtain ⟨child, hc, rfl⟩ := Option.map_eq_some_iff.mp hi
    simpa [Table.optional] using child_spec t h hc

private def ItemsAnswer (t : Table) (ids : List NodeId) (s : Status) : Prop :=
  ∀ table vs, Valid t table → resolveMany table ids = some vs →
    Agrees t.base.val s (vs.all Full.Node.completeNames)

private theorem answer_cons {t : Table} {ids : List NodeId} {a b : Status}
    (read : t.child i = ok a) (rest : a = .Present → ItemsAnswer t ids b) :
    ItemsAnswer t (i :: ids) (combined a b) := by
  intro table vs valid hit
  rw [resolveMany, List.mapM_cons] at hit
  cases first : resolve table i with
  | none => simp [first] at hit
  | some v =>
    cases tail : ids.mapM (resolve table) with
    | none => simp [first, tail] at hit
    | some more =>
      simp [first, tail] at hit
      subst vs
      have agree := child_spec t valid first
      rw [read, WP.spec_ok] at agree
      rw [List.all_cons]
      cases a with
      | Present => exact agree.combine (rest rfl table more valid tail)
      | Missing =>
        change v.completeNames = false at agree
        rw [agree]
        rfl
      | Earlier => exact agree

private theorem items_loop_spec (t : Table) (xs : Items) (i : Usize) :
    Table.items_loop t xs i ⦃ r => ItemsAnswer t (xs.values.val.drop i.val) r ⦄ := by
  unfold Table.items_loop
  dsimp only
  split
  · have hi : i.val < xs.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi]
    step as ⟨id, hid⟩
    rw [← hid]
    obtain ⟨s, hs, _⟩ := file.result_of_spec (child_total t id)
    rw [hs, Std.bind_ok]
    cases s with
    | Present =>
      simp only [Std.bind_ok, ↓reduceIte]
      step as ⟨j, hj⟩
      apply WP.spec_mono (items_loop_spec t xs j)
      intro out answer
      rw [hj] at answer
      exact answer_cons (b := out) hs (fun _ => answer)
    | Missing | Earlier =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact answer_cons (b := .Present) hs (by intro impossible; cases impossible)
  · rw [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac)]
    intro table vs _ hit
    simp [resolveMany] at hit
    subst vs
    rfl
termination_by xs.values.val.length - i.val
decreasing_by scalar_decr_tac

theorem items_total (t : Table) (xs : Items) : t.items xs ⦃ _ => True ⦄ :=
  WP.spec_mono (items_loop_spec t xs 0#usize) (fun _ _ => trivial)

theorem items_spec (t : Table) (h : Valid t table) {xs : Items} {nodes : Initial.Items Full.Node}
    (hi : resolveItems src table xs = some nodes) :
    t.items xs ⦃ r => Agrees t.base.val r (nodes.values.all Full.Node.completeNames) ⦄ := by
  unfold resolveItems at hi
  split at hi
  · obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    apply WP.spec_mono (items_loop_spec t xs 0#usize)
    intro r answer
    exact answer table vs h hv
  · contradiction

theorem optional_items_total (t : Table) (xs : Option Items) : t.optional_items xs ⦃ _ => True ⦄ := by
  cases xs with
  | none => exact (WP.spec_ok _).mpr trivial
  | some xs => exact items_total t xs

theorem optional_items_spec (t : Table) (h : Valid t table) {xs : Option Items}
    {nodes : Option (Initial.Items Full.Node)} (hi : resolveOptionalItems src table xs = some nodes) :
    t.optional_items xs ⦃ r => Agrees t.base.val r
      ((nodes.toList.flatMap Initial.Items.values).all Full.Node.completeNames) ⦄ := by
  cases xs with
  | none =>
    cases hi
    rw [Table.optional_items, WP.spec_ok]
    rfl
  | some xs =>
    obtain ⟨_, hc, rfl⟩ := Option.map_eq_some_iff.mp hi
    simpa [Table.optional_items] using items_spec t h hc

end seedbed_typescript.parser.full.names
