import Proofs.TypeScript.Parser.FullSignalTable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

def Valid (src : Source) (out : full.Table) (t : Table) (table : full.Table) : Prop :=
  ∀ i v, resolve table i = some v → (lookup t i).view out = Full.FileSignal.inspect src v

def optFlow (x : Option Full.Node) (f : Full.Node → ReadFlow) : ReadFlow :=
  (x.map f).getD .empty

def optMany (src : Source) (x : Option (Initial.Items Full.Node)) : ReadFlow :=
  (x.map fun ys => many src ys.values).getD .empty

variable {src : Source} {t : Table} {table out : full.Table}
  {i : NodeId} {v : Full.Node} {j : Option NodeId} {x : Option Full.Node}

theorem Valid.child (h : Valid src out t table) (hi : resolve table i = some v) :
    (lookup t i).useChild.view out = (Full.FileSignal.inspect src v).child := by
  rw [view_child, h i v hi]

theorem Valid.optional (h : Valid src out t table) (hi : resolveOptional table j = some x) :
    (maybe t Row.useChild j).view out =
      optFlow x (fun n => (Full.FileSignal.inspect src n).child) := by
  cases j with
  | none => cases hi; rfl
  | some i =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact h.child hv

theorem Valid.optional_name (h : Valid src out t table) (hi : resolveOptional table j = some x) :
    (maybe t Row.useName j).view out =
      optFlow x (fun n => (Full.FileSignal.inspect src n).masked) := by
  cases j with
  | none => cases hi; rfl
  | some i =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact congrArg Full.FileSignal.Row.masked (h i v hv)

theorem Valid.optional_body (h : Valid src out t table) (hi : resolveOptional table j = some x) :
    (maybe t Row.useBody j).view out =
      optFlow x (fun n => (Full.FileSignal.inspect src n).hidden) := by
  cases j with
  | none => cases hi; rfl
  | some i =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact congrArg Full.FileSignal.Row.hidden (h i v hv)

theorem optional_present (hi : resolveOptional table j = some x) : j.isSome = x.isSome := by
  cases j with
  | none => cases hi; rfl
  | some i => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hi; rfl

theorem resolved_cons {ids : List NodeId} {nodes : List Full.Node}
    (hi : resolveMany table (i :: ids) = some nodes) :
    ∃ n ns, resolve table i = some n ∧ resolveMany table ids = some ns ∧ nodes = n :: ns := by
  rw [resolveMany, List.mapM_cons] at hi
  cases head : resolve table i with
  | none => simp [head] at hi
  | some n =>
    cases tail : ids.mapM (resolve table) with
    | none => simp [head, tail] at hi
    | some ns =>
      simp [head, tail] at hi
      refine ⟨n, ns, ?_, ?_, hi.symm⟩ <;> first | rfl | exact tail

private theorem collect_ok (h : Valid src out t table) {ids : List NodeId}
    {ns : List Full.Node} (hi : resolveMany table ids = some ns) (f : Flow) :
    (collect t ids f).view out = (f.view out).join (many src ns) := by
  induction ids generalizing f ns with
  | nil => cases hi; exact (Full.FileSignal.Flow.join_empty _).symm
  | cons i ids ih =>
    obtain ⟨v, vs, head, tail, rfl⟩ := resolved_cons hi
    change (collect t ids (f.combine (lookup t i).useChild)).view out = _
    rw [ih tail, view_join, h.child head, many_cons, Full.FileSignal.Flow.join_assoc]

theorem resolved_items {xs : Items} {ns : Initial.Items Full.Node}
    (hi : resolveItems src table xs = some ns) : resolveMany table xs.values.val = some ns.values := by
  unfold resolveItems at hi
  split at hi
  · obtain ⟨_, hd, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact hd
  · contradiction

theorem Valid.items (h : Valid src out t table) {xs : Items} {ns : Initial.Items Full.Node}
    (hi : resolveItems src table xs = some ns) : (bundle t xs).view out = many src ns.values := by
  exact collect_ok h (resolved_items hi) .zero

theorem Valid.optional_items (h : Valid src out t table) {xs : Option Items}
    {ns : Option (Initial.Items Full.Node)} (hi : resolveOptionalItems src table xs = some ns) :
    (optBundle t xs).view out = optMany src ns := by
  cases xs with
  | none => cases hi; rfl
  | some xs =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact h.items hv

def keyword (decl : Bool) : Full.Kind := if decl then .declareKeyword else .exportKeyword

private theorem finds_tag (src : Source) (v : Full.Node) (b : Bool) :
    finds b (Full.FileSignal.inspect src v).tag = (v.kind == keyword b) := by
  change finds b (Full.FileSignal.tag src v) = _
  unfold Full.FileSignal.tag
  cases b <;> cases v.kind <;> try rfl
  all_goals
    simp only []
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem Valid.has (h : Valid src out t table) {xs : Items} {ns : Initial.Items Full.Node}
    (hi : resolveItems src table xs = some ns) (b : Bool) :
    (xs.values.val.any fun i => finds b (lookup t i).tag.view) =
      (ns.values.any fun n => n.kind == keyword b) := by
  have many := resolved_items hi
  generalize xs.values.val = ids at many ⊢
  generalize ns.values = vs at many ⊢
  clear hi
  induction ids generalizing vs with
  | nil => cases many; rfl
  | cons i ids ih =>
    obtain ⟨v, vs, head, tail, rfl⟩ := resolved_cons many
    have eq : (lookup t i).tag.view = (Full.FileSignal.inspect src v).tag :=
      congrArg Full.FileSignal.Row.tag (h i v head)
    rw [List.any_cons, List.any_cons, eq, finds_tag, ih vs tail]

end seedbed_typescript.parser.full.file_module
