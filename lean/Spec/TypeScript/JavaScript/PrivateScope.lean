import Spec.TypeScript.Full.CheckPrivateNameRun
import Spec.TypeScript.Full.CheckPrivateSteps

namespace Spec.TypeScript.JavaScript.PrivateScope

def body (a : Full.Ancestor) : Bool :=
  a.role == "members" && a.parent.kind.classLike

def names (src : Source) (n : Full.Node) : List (List Nat) :=
  (n.childrenAt "members").filterMap fun m => (Full.Privates.entry src m).map (·.key)

def environment (src : Source) (path : List Full.Ancestor) : List (List Nat) :=
  (path.filter body).flatMap fun a => names src a.parent

def declares (src : Source) (key : List Nat) (m : Full.Node) : Bool :=
  (Full.Privates.entry src m).any (·.key == key)

def bucket (src : Source) (route : List Nat → Nat) (i : Nat) (ms : List Full.Node) :
    List (List Nat) :=
  (ms.filterMap fun m => (Full.Privates.entry src m).map (·.key)).filter fun k => route k == i

theorem bucket_length (src : Source) (route : List Nat → Nat) (i : Nat) (ms : List Full.Node) :
    (bucket src route i ms).length ≤ ms.length := by
  unfold bucket
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filterMap_le _ _)

theorem bucket_none {src : Source} {m : Full.Node} (miss : Full.Privates.entry src m = none)
    (route : List Nat → Nat) (i : Nat) (ms : List Full.Node) :
    bucket src route i (ms ++ [m]) = bucket src route i ms := by
  simp [bucket, miss]

theorem bucket_some {src : Source} {m : Full.Node} {e : Full.Privates.Entry}
    (hit : Full.Privates.entry src m = some e) (route : List Nat → Nat) (i : Nat)
    (ms : List Full.Node) :
    bucket src route i (ms ++ [m]) =
      if route e.key = i then bucket src route i ms ++ [e.key] else bucket src route i ms := by
  by_cases same : route e.key = i <;> simp [bucket, hit, same]

theorem bucket_exact (src : Source) (route : List Nat → Nat) (key : List Nat)
    (ms : List Full.Node) :
    (bucket src route (route key) ms).any (· == key) = ms.any (declares src key) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bucket, declares, List.any_eq_true, List.mem_filter, List.mem_filterMap,
    Option.map_eq_some_iff, Option.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨⟨m, hm, e, hit, rfl⟩, _⟩, same⟩
    exact ⟨m, hm, e, hit, same⟩
  · rintro ⟨m, hm, e, hit, same⟩
    exact ⟨key, ⟨⟨m, hm, e, hit, same⟩, rfl⟩, rfl⟩

def exposes (src : Source) (key : List Nat) (a : Full.Ancestor) : Bool :=
  body a && (a.parent.childrenAt "members").any (declares src key)

def declared (src : Source) (key : List Nat) (path : List Full.Ancestor) : Bool :=
  path.any (exposes src key)

theorem declared_iff (src : Source) (key : List Nat) (path : List Full.Ancestor) :
    declared src key path = true ↔ key ∈ environment src path := by
  simp only [declared, exposes, declares, environment, names, List.any_eq_true,
    List.mem_flatMap, List.mem_filter, List.mem_filterMap, Option.map_eq_some_iff,
    Option.any_eq_true, beq_iff_eq, Bool.and_eq_true, and_assoc]

theorem outer_visible {src : Source} {key : List Nat} {path : List Full.Ancestor}
    (outer : declared src key path = true) (inner : List Full.Ancestor) :
    declared src key (inner ++ path) = true := by
  rw [declared, List.any_append, show path.any (exposes src key) = true from outer, Bool.or_true]

theorem skip (src : Source) (key : List Nat) (a : Full.Ancestor) (path : List Full.Ancestor)
    (other : a.role ≠ "members" ∨ a.parent.kind.classLike = false) :
    declared src key (a :: path) = declared src key path := by
  rcases other with role | kind
  · simp [declared, exposes, body, role]
  · simp [declared, exposes, body, kind]

def declaration (a : Full.Ancestor) (outer : List Full.Ancestor) : Bool :=
  a.role == "name" && Full.Privates.member a.parent.kind && outer.head?.any body

def reference (a : Full.Ancestor) : Bool :=
  if a.parent.kind == .propertyAccessExpression then
    a.role == "name" && !(a.parent.atRole "expression").any (·.kind == .superKeyword)
  else a.parent.kind == .binaryExpression && Full.PrivateCheck.membership a.parent (a.role == "left")

def valid (src : Source) (span : Span) (path : List Full.Ancestor) : Bool :=
  match path with
  | [] => false
  | a :: outer =>
    declaration a outer || (reference a &&
      (Full.SourceKey.value src span .privateName).any fun key => declared src key path)

theorem valid_iff (src : Source) (span : Span) (a : Full.Ancestor) (outer : List Full.Ancestor) :
    valid src span (a :: outer) = true ↔ declaration a outer = true ∨
      reference a = true ∧ ∃ key, Full.SourceKey.value src span .privateName = some key ∧
        key ∈ environment src (a :: outer) := by
  simp only [valid, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, declared_iff]

def violation (src : Source) (v : Full.Visit) : Option Span :=
  if v.node.kind == .privateIdentifier && !valid src v.node.span v.path then some v.node.span
  else none

def issues (src : Source) (root : Full.Node) : List Span :=
  (root.visits []).filterMap (violation src)

theorem clean (src : Source) (root : Full.Node) :
    issues src root = [] ↔ ∀ v ∈ root.visits [], v.node.kind = .privateIdentifier →
      valid src v.node.span v.path = true := by
  rw [issues, List.filterMap_eq_nil_iff]
  simp [violation]

end Spec.TypeScript.JavaScript.PrivateScope
