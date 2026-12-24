import Proofs.TypeScript.Parser.FullNamesTable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

private def valueOf (m : Result Status) : Status :=
  match m.match with
  | .ok r => r
  | .vis _ _ | .div => .Missing

private theorem status_ok {m : Result Status} (total : m ⦃ _ => True ⦄) :
    m = ok (valueOf m) := by
  obtain ⟨_, eq, _⟩ := file.result_of_spec total
  simp [eq, valueOf]

def readName (start stop : Usize) := valueOf («name» start stop)

theorem name_eq (start stop : Usize) :
    «name» start stop = ok (readName start stop) :=
  status_ok (name_total start stop)

theorem readName_agrees (base : Nat) (start stop : Usize) :
    Agrees base (readName start stop) (start.val != stop.val) := by
  have good := name_agrees base start stop
  rw [name_eq, WP.spec_ok] at good
  exact good

def readOptional (t : Table) (i : Option NodeId) := valueOf (t.optional i)
def readItems (t : Table) (xs : Items) := valueOf (t.items xs)
def readOptionalItems (t : Table) (xs : Option Items) := valueOf (t.optional_items xs)

theorem child_eq (t : Table) (i : NodeId) :
    t.child i = ok (lookup t i).all := by
  rw [Table.child, get_eq, Std.bind_ok]

theorem optional_eq (t : Table) (i : Option NodeId) :
    t.optional i = ok (readOptional t i) :=
  status_ok (optional_total t i)

theorem items_eq (t : Table) (xs : Items) :
    t.items xs = ok (readItems t xs) :=
  status_ok (items_total t xs)

theorem optional_items_eq (t : Table) (xs : Option Items) :
    t.optional_items xs = ok (readOptionalItems t xs) :=
  status_ok (optional_items_total t xs)

variable {src : Source} {t : Table} {table : full.Table} {v : Full.Node}

theorem Valid.readNode (h : Valid t table) {i : NodeId} (hi : resolve table i = some v) :
    Matches t.base.val (names.lookup t i) v := by
  have good := get_spec t h hi
  rw [get_eq, WP.spec_ok] at good
  exact good

theorem Valid.child (h : Valid t table) {i : NodeId} (hi : resolve table i = some v) :
    Agrees t.base.val (names.lookup t i).all v.completeNames :=
  (h.readNode hi).1

theorem Valid.optional (h : Valid t table) {i : Option NodeId} {x : Option Full.Node}
    (hi : resolveOptional table i = some x) :
    Agrees t.base.val (readOptional t i) (x.toList.all Full.Node.completeNames) := by
  have good := optional_spec t h hi
  rw [optional_eq, WP.spec_ok] at good
  exact good

theorem Valid.items (h : Valid t table) {xs : Items} {nodes : Initial.Items Full.Node}
    (hi : resolveItems src table xs = some nodes) :
    Agrees t.base.val (readItems t xs) (nodes.values.all Full.Node.completeNames) := by
  have good := items_spec t h hi
  rw [items_eq, WP.spec_ok] at good
  exact good

theorem Valid.optionalItems (h : Valid t table) {xs : Option Items} {nodes : Option (Initial.Items Full.Node)}
    (hi : resolveOptionalItems src table xs = some nodes) :
    Agrees t.base.val (readOptionalItems t xs)
      ((nodes.toList.flatMap Initial.Items.values).all Full.Node.completeNames) := by
  have good := optional_items_spec t h hi
  rw [optional_items_eq, WP.spec_ok] at good
  exact good

def readAction (t : Table) (q : Option NodeId) : Access → Status
  | .Call types args => combined (readOptional t q)
    (combined (readOptionalItems t types) (readItems t args))
  | .Tagged types tag => combined (readOptional t q)
    (combined (readOptionalItems t types) (lookup t tag).all)
  | .Property i | .Element i => combined (readOptional t q) (lookup t i).all
  | .NonNull => .Present

theorem action_eq (t : Table) (q : Option NodeId) (a : Access) :
    action t q a = ok (readAction t q a) := by
  cases a <;> simp only [action, readAction, optional_eq, items_eq, optional_items_eq,
    child_eq, join_eq, Std.bind_ok]

theorem inspect_total (t : Table) (n : full.Node) : inspect t n ⦃ _ => True ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  cases kind <;> simp only [inspect, declaration, parameters, statement, compound, arrow, callable, function_status, signature, named, name_eq, action_eq,
    object_member, object_status, module_status, jsx_status,
    optional_eq, items_eq, optional_items_eq, child_eq, get_eq, join_eq, plain_eq, parameter_eq,
    Std.bind_ok, WP.spec_ok]

end seedbed_typescript.parser.full.names
