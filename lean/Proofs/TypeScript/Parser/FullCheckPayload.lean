import Proofs.TypeScript.Parser.FullCheckHandle
import Proofs.TypeScript.Parser.FullSignalValid
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

inductive Child (src : Source) (x : SourceFile) : Option Handle → Option Full.Node → Prop
  | none : Child src x none none
  | some {h n} (rep : Rep src x h n) : Child src x (some h) (some n)

def CoversIds (src : Source) (x : SourceFile) (t : Table) : Prop :=
  ∀ {i n}, resolve t i = some n → Means src x.parser i n

structure Many (src : Source) (x : SourceFile) (xs : Items) (vs : Initial.Items Full.Node) :
    Prop where
  span : specSpan xs.span = vs.span
  trailing : xs.trailing_comma = vs.trailingComma
  index : ∀ i : Nat, Child src x (xs.values.val[i]?.map Handle.Arena) vs.values[i]?

inductive DataRel (src : Source) (x : SourceFile) : Value → Payload → Prop
  | singleton {start : Usize} {stop : Usize} {h : Handle} {v : Full.Node}
      (rep : Rep src x h v) (last : v.span.stop = stop.val) :
      DataRel src x (.Singleton ⟨start, stop⟩ h) (.many (some (Full.arrowSingleton start.val v)))
  | ambient {xs vs} (rel : Many src x xs vs) :
      DataRel src x (.Ambient xs)
        (.many (some { vs with values := vs.values.map Full.ambientModifier }))
  | one {h v} (child : Child src x h v) : DataRel src x (.One h) (.one v)
  | absent : DataRel src x (.Many none) (.many none)
  | many {xs vs} (rel : Many src x xs vs) : DataRel src x (.Many (some xs)) (.many (some vs))
  | token (k : Option token.TokenKind) : DataRel src x (.Token k) (.token (k.map specTokenKind))
  | flag (b : Bool) : DataRel src x (.Flag b) (.flag b)
  | derived (recipe : Full.Derived) : DataRel src x .Derived (.derived recipe)

inductive Read (src : Source) (x : SourceFile) : Option Field → Option Cell → Prop
  | endOfSlots : Read src x none none
  | cell {f : Field} {c : Cell} (role : RoleRel f.role c.role) (value : DataRel src x f.value c.value) :
      Read src x (some f) (some c)

def FieldsOk (src : Source) (x : SourceFile) (h : Handle) (n : Full.Node) : Prop :=
  ∀ k : Usize, field x h k ⦃ r => Read src x r (fields n)[k.val]? ⦄

def HeaderOk (x : SourceFile) (h : Handle) (n : Full.Node) : Prop :=
  header x h ⦃ r => ∃ info, r = some info ∧ HeaderRel info n ⦄

structure Complete (src : Source) (x : SourceFile) : Prop where
  header : ∀ {h n}, At src x h n → HeaderOk x h n
  fields : ∀ {h n}, At src x h n → FieldsOk src x h n

variable {src : Source} {x : SourceFile} {t : Table}

theorem prior (x : SourceFile) (src : Source) (i : NodeId) :
    CoversIds src x (decode src (x.parser.nodes.val.take i.val)) :=
  fun {_ _} h => (resolve_child (parent := i) (a := x.parser) h).2

def maybe : Option NodeId → Option Handle
  | none => none
  | some i => some (.Arena i)

theorem handle_eq (i : Option NodeId) : handle i = ok (maybe i) := by
  cases i <;> rfl

theorem CoversIds.optional (ct : CoversIds src x t) {i : Option NodeId} {v : Option Full.Node}
    (read : resolveOptional t i = some v) : Child src x (maybe i) v := by
  cases i with
  | none => cases read; exact .none
  | some id =>
    obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp read
    exact .some (.arena (ct found))

theorem CoversIds.index (ct : CoversIds src x t) {ids : List NodeId} {ns : List Full.Node}
    (read : resolveMany t ids = some ns) (i : Nat) :
    Child src x (ids[i]?.map Handle.Arena) ns[i]? := by
  induction ids generalizing ns i with
  | nil =>
    cases read
    simp only [List.getElem?_nil, Option.map_none]
    exact .none
  | cons id ids ih =>
    obtain ⟨n, rest, found, tail, rfl⟩ := file_module.resolved_cons read
    cases i with
    | zero => exact .some (.arena (ct found))
    | succ i => exact ih tail i

theorem CoversIds.many (ct : CoversIds src x t) {xs : Items} {ns : Initial.Items Full.Node}
    (read : resolveItems src t xs = some ns) : Many src x xs ns := by
  unfold resolveItems at read
  split at read
  · obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨rfl, rfl, ct.index hv⟩
  · contradiction

theorem CoversIds.optMany (ct : CoversIds src x t)
    {xs : Option Items} {ns : Option (Initial.Items Full.Node)}
    (read : resolveOptionalItems src t xs = some ns) : DataRel src x (.Many xs) (.many ns) := by
  cases xs with
  | none => cases read; exact .absent
  | some ys =>
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp read
    exact .many (ct.many hv)

end seedbed_typescript.parser.full.check_view
