import Spec.TypeScript.Full.PragmaFile

namespace Spec.TypeScript.Full

inductive Directive where
  | reference (issue : Option PragmaIssue)
  | moduleName (range : Span) (named : Bool)
  deriving DecidableEq, Repr

def directive (p : Pragma) : Option Directive :=
  match p with
  | .reference .. => some (.reference p.referenceIssue)
  | .amd range (.moduleName key) => some (.moduleName range (key.start < key.stop))
  | .amd _ (.dependency ..) => none

def Directive.isModule : Directive → Bool
  | .reference _ => false
  | .moduleName .. => true

def Directive.step (modules named : Bool) : Directive → Bool × Option PragmaIssue
  | .reference issue => (named, if modules then none else issue)
  | .moduleName range value => (value, if modules && named then some (.duplicateModule range) else none)

def directiveIssues (modules : Bool) : Bool → List Directive → List PragmaIssue
  | _, [] => []
  | named, x :: rest =>
    let pair := x.step modules named
    pair.2.toList ++ directiveIssues modules pair.1 rest

def orderedIssues (xs : List Directive) :=
  let modules := xs.head?.any Directive.isModule
  directiveIssues modules false xs ++ directiveIssues (!modules) false xs

private theorem refIssues (ps : List Pragma) (named : Bool) :
    directiveIssues false named (ps.filterMap directive) = ps.filterMap Pragma.referenceIssue := by
  induction ps generalizing named with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | reference r v =>
      cases h : (Pragma.reference r v).referenceIssue <;>
        simp [directive, directiveIssues, Directive.step, h, ih]
    | amd r v =>
      cases v with
      | moduleName => simp [directive, directiveIssues, Directive.step, ih]; rfl
      | dependency => exact ih named

private theorem modIssues (ps : List Pragma) (named : Bool) :
    directiveIssues true named (ps.filterMap directive) = moduleIssues named ps := by
  induction ps generalizing named with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | reference r v => simp [directive, directiveIssues, Directive.step, moduleIssues, ih]
    | amd r v =>
      cases v with
      | moduleName => cases named <;> simp [directive, directiveIssues, Directive.step, moduleIssues, ih]
      | dependency => exact ih named

private def priority : List PragmaName → Bool
  | [] => false
  | .reference :: _ => false
  | .amdModule :: _ => true
  | .amdDependency :: ns => priority ns

private theorem priority_eq (ps : List Pragma) :
    priority (ps.map Pragma.name) = (ps.filterMap directive).head?.any Directive.isModule := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | reference => rfl
    | amd r v => cases v <;> first | rfl | exact ih

private def group (refs mods : List PragmaIssue) : PragmaName → List PragmaIssue
  | .reference => refs
  | .amdModule => mods
  | .amdDependency => []

private theorem grouped (ns : List PragmaName) (refs mods : List PragmaIssue) :
    ns.eraseDups.flatMap (group refs mods) =
      let rs := if .reference ∈ ns then refs else []
      let ms := if .amdModule ∈ ns then mods else []
      if priority ns then ms ++ rs else rs ++ ms := by
  match ns with
  | [] => simp [priority]
  | x :: xs =>
    rw [List.eraseDups_cons, List.flatMap_cons, grouped]
    cases x with
    | reference | amdModule =>
      simp [List.mem_filter, group, priority]
    | amdDependency =>
      have h : priority (xs.filter fun b => !b == .amdDependency) = priority xs := by
        induction xs with
        | nil => rfl
        | cons a xs ih => cases a <;> simp [priority, ih]
      simp [List.mem_filter, group, priority, h]
termination_by ns.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem absentRefs (ps : List Pragma) (h : PragmaName.reference ∉ ps.map Pragma.name) :
    ps.filterMap Pragma.referenceIssue = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    cases p with
    | reference => exact False.elim (h.1 rfl)
    | amd => exact ih h.2

private theorem absentMods (ps : List Pragma) (h : PragmaName.amdModule ∉ ps.map Pragma.name) :
    moduleIssues false ps = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    cases p with
    | reference => exact ih h.2
    | amd r v =>
      cases v with
      | moduleName => exact False.elim (h.1 rfl)
      | dependency => exact ih h.2

theorem orderedIssues_eq (ps : List Pragma) :
    orderedIssues (ps.filterMap directive) = pragmaIssues ps := by
  change _ = (ps.map Pragma.name).eraseDups.flatMap
    (group (ps.filterMap Pragma.referenceIssue) (moduleIssues false ps))
  rw [grouped, priority_eq, orderedIssues]
  have hr : (if .reference ∈ ps.map Pragma.name then ps.filterMap Pragma.referenceIssue else [])
      = ps.filterMap Pragma.referenceIssue := by split <;> first | rfl | exact (absentRefs ps ‹_›).symm
  have hm : (if .amdModule ∈ ps.map Pragma.name then moduleIssues false ps else [])
      = moduleIssues false ps := by split <;> first | rfl | exact (absentMods ps ‹_›).symm
  rw [hr, hm]
  cases (ps.filterMap directive).head?.any Directive.isModule <;>
    simp [refIssues, modIssues]

theorem directiveIssues_size (xs : List Directive) (m a b : Bool) :
    (directiveIssues m a xs).length + (directiveIssues (!m) b xs).length ≤ xs.length := by
  induction xs generalizing a b with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have step := ih (x.step m a).1 (x.step (!m) b).1
    have bound : (x.step m a).2.toList.length + (x.step (!m) b).2.toList.length ≤ 1 := by
      cases x with
      | reference issue => cases m <;> cases issue <;> simp [Directive.step]
      | moduleName range => cases m <;> cases a <;> cases b <;> simp [Directive.step]
    rw [List.length_cons, directiveIssues, directiveIssues]
    simp only [List.length_append]
    rw [Nat.add_add_add_comm]
    rw [Nat.add_comm xs.length 1]
    exact Nat.add_le_add bound step

end Spec.TypeScript.Full
