import Proofs.TypeScript.Parser.FullSignalFlow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

def Stored.restore : Stored → Row
  | .Inline x =>
    ⟨⟨none, x.tree.possible, x.tree.ts, x.tree.tsx⟩,
      ⟨none, x.tail.possible, x.tail.ts, x.tail.tsx⟩,
      x.tag, x.active, x.passes, x.accepts, x.explicit⟩
  | .WithMeta r => r

theorem unpack_eq (s : Stored) : unpack s = ok s.restore := by
  cases s <;> simp [unpack, flow, Stored.restore]

theorem pack_restore (r : Row) : ∃ s : Stored, pack r = ok s ∧ s.restore = r := by
  rcases r with ⟨⟨_ | _, _, _, _⟩, ⟨_ | _, _, _, _⟩, _, _, _, _, _⟩ <;>
    simp [pack, core.option.Option.is_some, signals, Stored.restore]

def lookup (t : Table) (i : NodeId) : Row :=
  ((t.entries.val[i.val]?).map Stored.restore).getD (pureRow .zero false)

private theorem get_lookup (t : Table) (i : NodeId) :
    t.get i ⦃ r => r = lookup t i ⦄ := by
  unfold Table.get lookup
  simp only []
  split
  · have hi : i.val < t.entries.val.length := by scalar_tac
    step as ⟨r, hr⟩
    rw [unpack_eq, WP.spec_ok, List.getElem?_eq_getElem hi, hr]
    rfl
  · have hi : t.entries.val.length ≤ i.val := by scalar_tac
    rw [List.getElem?_eq_none hi]
    rw [empty_eq, Std.bind_ok, ordinary_eq, WP.spec_ok]
    rfl

theorem get_eq (t : Table) (i : NodeId) : t.get i = ok (lookup t i) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (get_lookup t i)
  exact eq

theorem at_child (t : Table) (i : NodeId) : t.child i = ok (lookup t i).useChild := by
  rw [Table.child, get_eq, Std.bind_ok, child_eq]

theorem at_name (t : Table) (i : NodeId) : t.name i = ok (lookup t i).useName := by
  rw [Table.name, get_eq, Std.bind_ok, masked_eq]

theorem at_body (t : Table) (i : NodeId) : t.body i = ok (lookup t i).useBody := by
  rw [Table.body, get_eq, Std.bind_ok, hidden_eq]

def maybe (t : Table) (fn : Row → Flow) (i : Option NodeId) : Flow :=
  (i.map fun n => fn (lookup t n)).getD .zero

theorem at_optional (t : Table) (i : Option NodeId) : t.optional i = ok (maybe t Row.useChild i) := by
  cases i with
  | none => exact empty_eq
  | some i => exact at_child t i

theorem at_optional_name (t : Table) (i : Option NodeId) :
    t.optional_name i = ok (maybe t Row.useName i) := by
  cases i with
  | none => exact empty_eq
  | some i => exact at_name t i

theorem at_optional_body (t : Table) (i : Option NodeId) :
    t.optional_body i = ok (maybe t Row.useBody i) := by
  cases i with
  | none => exact empty_eq
  | some i => exact at_body t i

def collect (t : Table) (xs : List NodeId) (acc : Flow) : Flow :=
  xs.foldl (fun x i => x.combine (lookup t i).useChild) acc

private theorem items_steps (t : Table) (xs : Items) (i : Usize) (acc : Flow) :
    Table.items_loop t xs i acc ⦃ out => out = collect t (xs.values.val.drop i.val) acc ⦄ := by
  unfold Table.items_loop
  simp only []
  split
  · have hi : i.val < xs.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi]
    step as ⟨id, hid⟩
    rw [at_child, Std.bind_ok, join_eq, Std.bind_ok]
    step as ⟨j, hj⟩
    rw [← hid, ← hj]
    exact items_steps t xs j _
  · rw [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac)]
    rfl
termination_by xs.values.val.length - i.val
decreasing_by scalar_decr_tac

def bundle (t : Table) (xs : Items) := collect t xs.values.val .zero

def optBundle (t : Table) (xs : Option Items) : Flow := (xs.map (bundle t)).getD .zero

theorem at_items (t : Table) (xs : Items) : t.items xs = ok (bundle t xs) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (items_steps t xs 0#usize .zero)
  rw [Table.items, empty_eq, Std.bind_ok, eq]
  rfl

theorem at_optional_items (t : Table) (xs : Option Items) :
    t.optional_items xs = ok (optBundle t xs) := by
  cases xs with
  | none => exact empty_eq
  | some a => exact at_items t a

def finds (decl : Bool) (k : ReadTag) : Bool :=
  if decl then decide (k = .declareWord) else decide (k = .exportWord)

private theorem has_steps (t : Table) (xs : Items) (decl : Bool) (i : Usize) :
    Table.has_loop t xs decl i ⦃ out =>
      out = (xs.values.val.drop i.val).any fun j => finds decl (lookup t j).tag.view ⦄ := by
  unfold Table.has_loop
  simp only []
  split
  · have hi : i.val < xs.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, List.any_cons]
    step as ⟨id, hid⟩
    rw [← hid, get_eq, Std.bind_ok]
    have cont : (do let j ← i + 1#usize; Table.has_loop t xs decl j)
        ⦃ out => out = (xs.values.val.drop (i.val + 1)).any fun j =>
          finds decl (lookup t j).tag.view ⦄ := by
      step as ⟨j, hj⟩
      rw [← hj]
      exact has_steps t xs decl j
    cases decl <;> cases (lookup t id).tag <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;>
      first | exact cont | exact (WP.spec_ok _).mpr rfl
  · rw [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac)]
    rfl
termination_by xs.values.val.length - i.val
decreasing_by scalar_decr_tac

theorem at_has (t : Table) (xs : Items) (decl : Bool) :
    t.has xs decl = ok (xs.values.val.any fun i => finds decl (lookup t i).tag.view) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (has_steps t xs decl 0#usize)
  exact eq

end seedbed_typescript.parser.full.file_module
