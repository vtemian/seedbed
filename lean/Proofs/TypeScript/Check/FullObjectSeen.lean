import Proofs.TypeScript.Check.PropertyName
import Spec.TypeScript.Full.CheckObject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.object_check

open Spec.TypeScript
open parser.full.check_view property_key

def sorted : Full.Kind → «Sort»
  | .propertyAssignment | .shorthandPropertyAssignment => .Data
  | .methodDeclaration => .Method
  | .getAccessor => .Getter
  | .setAccessor => .Setter
  | _ => .Other

theorem sort_eq (t : Tag) : sort t = ok (sorted t.view) := by
  cases t <;> simp only [sort, data, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

def isData : «Sort» → Bool
  | .Data => true
  | _ => false

def isMethod : «Sort» → Bool
  | .Method => true
  | _ => false

def isGetter : «Sort» → Bool
  | .Getter => true
  | _ => false

def isSetter : «Sort» → Bool
  | .Setter => true
  | _ => false

theorem data_sorted (k : Full.Kind) : k.dataProperty = isData (sorted k) := by
  cases k <;> rfl

theorem method_sorted (k : Full.Kind) : (k == .methodDeclaration) = isMethod (sorted k) := by
  cases k <;> rfl

theorem getter_sorted (k : Full.Kind) : (Full.Kind.getAccessor == k) = isGetter (sorted k) := by
  cases k <;> rfl

theorem setter_sorted (k : Full.Kind) : (Full.Kind.setAccessor == k) = isSetter (sorted k) := by
  cases k <;> rfl

theorem accessor_sorted (k : Full.Kind) :
    k.accessorMember = (isGetter (sorted k) || isSetter (sorted k)) := by
  cases k <;> rfl

structure Sees (p : Prior) (kinds : List Full.Kind) : Prop where
  latest : p.latest = kinds.head?.map sorted
  getter : p.getter = kinds.contains .getAccessor
  setter : p.setter = kinds.contains .setAccessor

theorem noted_spec {p : Prior} {kinds : List Full.Kind} (h : Sees p kinds) (k : Full.Kind) :
    noted p (sorted k) ⦃ r => Sees r (k :: kinds) ⦄ := by
  have g := getter_sorted k
  have s := setter_sorted k
  have gs : (k :: kinds).contains Full.Kind.getAccessor = (isGetter (sorted k) || p.getter) := by
    rw [List.contains_cons, g, h.getter]
  have ss : (k :: kinds).contains Full.Kind.setAccessor = (isSetter (sorted k) || p.setter) := by
    rw [List.contains_cons, s, h.setter]
  have head : (k :: kinds).head?.map sorted = some (sorted k) := rfl
  generalize sorted k = sort_ at *
  cases sort_ <;> exact (WP.spec_ok _).mpr ⟨head.symm, gs.symm, ss.symm⟩

def label : Clash → Alternative .object_check
  | .Data => ⟨"duplicate_data", by decide⟩
  | .Method => ⟨"duplicate_method", by decide⟩
  | .Accessor => ⟨"duplicate_accessor", by decide⟩
  | .Conflict => ⟨"conflict", by decide⟩

private def table (a b : «Sort») (seen : Bool) : Option (Alternative .object_check) := do
  if isData a && isData b then return ⟨"duplicate_data", by decide⟩
  if isMethod a && isMethod b then return ⟨"duplicate_method", by decide⟩
  if (isGetter a || isSetter a) && (isGetter b || isSetter b) then
    guard seen
    return ⟨"duplicate_accessor", by decide⟩
  return ⟨"conflict", by decide⟩

private theorem same_method (a b : Full.Kind) :
    (a == .methodDeclaration && b == a) = (isMethod (sorted a) && isMethod (sorted b)) := by
  rw [← method_sorted, ← method_sorted]
  by_cases h : a = .methodDeclaration
  · rw [h]
  · rw [beq_eq_false_iff_ne.mpr h, Bool.false_and, Bool.false_and]

private theorem collision_table (kind first : Full.Kind) (rest : List Full.Kind) :
    Full.collision kind (first :: rest) =
      table (sorted first) (sorted kind) ((first :: rest).contains kind) := by
  have shape : Full.collision kind (first :: rest) = (do
      if first.dataProperty && kind.dataProperty then return ⟨"duplicate_data", by decide⟩
      if first == .methodDeclaration && kind == first then
        return ⟨"duplicate_method", by decide⟩
      if first.accessorMember && kind.accessorMember then
        guard ((first :: rest).contains kind)
        return ⟨"duplicate_accessor", by decide⟩
      return ⟨"conflict", by decide⟩) := rfl
  rw [shape, data_sorted, data_sorted, same_method, accessor_sorted, accessor_sorted]
  rfl

private theorem contains_sorted {kind : Full.Kind} {kinds : List Full.Kind} :
    (isGetter (sorted kind) = true → kinds.contains kind = kinds.contains .getAccessor) ∧
      (isSetter (sorted kind) = true → kinds.contains kind = kinds.contains .setAccessor) := by
  constructor
  · intro h
    rw [← getter_sorted] at h
    rw [← beq_iff_eq.mp h]
  · intro h
    rw [← setter_sorted] at h
    rw [← beq_iff_eq.mp h]

private def repeated (seen : Bool) : Option Clash := if seen then some .Accessor else none

private def clashed (a b : «Sort») (p : Prior) : Option Clash :=
  match b with
  | .Data => some (if isData a then .Data else .Conflict)
  | .Method => some (if isMethod a then .Method else .Conflict)
  | .Getter => if isGetter a || isSetter a then repeated p.getter else some .Conflict
  | .Setter => if isGetter a || isSetter a then repeated p.setter else some .Conflict
  | .Other => some .Conflict

private theorem accessor_eq (seen : Bool) : accessor seen = ok (repeated seen) := by
  cases seen <;> rfl

private theorem clash_eq (a b : «Sort») (p : Prior) : clash a b p = ok (clashed a b p) := by
  cases b <;> cases a <;>
    simp only [clash, paired, accessor_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem label_repeated (seen : Bool) : (repeated seen).map label =
    (do guard (seen = true); return ⟨"duplicate_accessor", by decide⟩) := by
  cases seen <;> rfl

theorem collision_spec {p : Prior} {kinds : List Full.Kind} (h : Sees p kinds)
    (kind : Full.Kind) :
    collision (sorted kind) p ⦃ r => r.map label = Full.collision kind kinds ⦄ := by
  rw [collision, h.latest]
  cases kinds with
  | nil => exact (WP.spec_ok _).mpr rfl
  | cons first rest =>
    rw [collision_table]
    have get := h.getter
    have set_ := h.setter
    obtain ⟨g, s⟩ := contains_sorted (kind := kind) (kinds := first :: rest)
    rw [← get] at g
    rw [← set_] at s
    change clash (sorted first) (sorted kind) p ⦃ _ ⦄
    rw [clash_eq, WP.spec_ok]
    generalize (first :: rest).contains kind = seen at g s ⊢
    generalize sorted kind = b at g s ⊢
    generalize sorted first = a
    cases b with
    | Getter =>
      rw [g rfl]
      cases a <;> first | exact label_repeated _ | rfl
    | Setter =>
      rw [s rfl]
      cases a <;> first | exact label_repeated _ | rfl
    | _ => cases a <;> rfl

variable {src : Slice U8}

structure Matches (src : Slice U8) (e : Entry) (want : List Nat × Full.Kind) : Prop where
  key : e.key.Reads src want.1
  print : e.print.val = print want.1
  sort : e.sort = sorted want.2

def picked (key : List Nat) (seen : List (List Nat × Full.Kind)) : List Full.Kind :=
  seen.filterMap fun e => if e.1 == key then some e.2 else none

theorem compared_spec {p : Prior} {seen : List (List Nat × Full.Kind)} {e next : Entry}
    {a b : List Nat × Full.Kind} (h : Sees p (picked b.1 seen)) (l : Matches src e a)
    (r : Matches src next b) :
    compared src p e next ⦃ q => Sees q (picked b.1 (a :: seen)) ⦄ := by
  have shape : picked b.1 (a :: seen) =
      if a.1 == b.1 then a.2 :: picked b.1 seen else picked b.1 seen := by
    rw [picked, List.filterMap_cons]
    cases a.1 == b.1 <;> rfl
  rw [compared, shape]
  by_cases same : e.print = next.print
  · rw [ite_eq_left same]
    apply WP.spec_bind (same_key_spec l.key r.key)
    rintro _ rfl
    cases a.1 == b.1 with
    | false => exact (WP.spec_ok _).mpr h
    | true =>
      rw [l.sort]
      exact noted_spec h a.2
  · have differ : a.1 ≠ b.1 := by
      intro eq
      refine same (UScalar.eq_of_val_eq ?_)
      rw [l.print, r.print, eq]
    rw [ite_eq_right same, beq_eq_false_iff_ne.mpr differ]
    exact (WP.spec_ok _).mpr h

theorem earlier_loop_spec {entries : Slice Entry} {want : List (List Nat × Full.Kind)}
    (all : List.Forall₂ (Matches src) entries.val want) {next : Entry} {b : List Nat × Full.Kind}
    (r : Matches src next b) (fuel : Nat) : ∀ (p : Prior) (i : Usize),
      entries.val.length - i.val ≤ fuel → Sees p (picked b.1 (want.take i.val).reverse) →
      earlier_loop src entries next p i ⦃ q => Sees q (picked b.1 want.reverse) ⦄ := by
  have size := all.length_eq
  induction fuel with
  | zero =>
    intro p i left h
    rw [earlier_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [List.take_of_length_le (by scalar_tac)] at h
    exact h
  | succ fuel ih =>
    intro p i left h
    rw [earlier_loop.eq_def]
    by_cases more : i.val < entries.val.length
    · rw [ite_eq_left (by scalar_tac)]
      have inside : i.val < want.length := by rw [← size]; exact more
      have related := List.forall₂_iff_get.mp all |>.2 i.val more inside
      apply WP.spec_bind (Pₘ := fun e => e = entries.val[i.val]) (by
        step as ⟨e, he⟩
        rw [he])
      rintro _ rfl
      apply WP.spec_bind (compared_spec h related r)
      intro q hq
      have move : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
        step as ⟨j, hj⟩
        exact hj
      apply WP.spec_bind move
      intro j hj
      refine ih q j (by scalar_tac) ?_
      rw [hj, List.take_succ_eq_append_getElem inside, List.reverse_append]
      exact hq
    · rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      rw [List.take_of_length_le (by scalar_tac)] at h
      exact h

theorem earlier_spec {entries : Slice Entry} {want : List (List Nat × Full.Kind)}
    (all : List.Forall₂ (Matches src) entries.val want) {next : Entry} {b : List Nat × Full.Kind}
    (r : Matches src next b) :
    earlier src entries next ⦃ q => Sees q (picked b.1 want.reverse) ⦄ :=
  earlier_loop_spec all r _ _ 0#usize (Nat.le_refl _) ⟨rfl, rfl, rfl⟩

end seedbed_typescript.check.object_check
